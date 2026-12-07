#!/usr/bin/env python3
"""核查甲路格式、Unicode 区间、摘句、摘要及缺录清单覆盖。"""

import argparse
from collections import Counter
import importlib.util
from pathlib import Path
import subprocess
import sys

# 在 -I 下只载入本批的共享输入读取函数，不修改 sys.path 或准入目录。
HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("fm09d_discovery", HERE.parent / "find_missing_maintext.py")
D = importlib.util.module_from_spec(SPEC)
sys.dont_write_bytecode = True
SPEC.loader.exec_module(D)

KEYS = ("id", "lesson", "line", "quote_spans", "author_spans", "verdict",
        "nonauthor_kind", "reason", "author_text_sha256")
KINDS = {"none", "editor_note", "quoted_other", "reader", "non_body", "not_found"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_spans(value, size, field):
    require(isinstance(value, list), f"{field} 须为数组")
    previous = 0
    for pair in value:
        require(isinstance(pair, list) and len(pair) == 2
                and all(type(x) is int for x in pair), f"{field} 须为两个整数的数组")
        start, end = pair
        require(previous <= start < end <= size, f"{field} 反序、交叠或越界：{pair}，行长 {size}")
        previous = end


def location(record):
    key = (record["id"], record["lesson"], record["line"])
    require(type(key[0]) is int and isinstance(key[1], str) and type(key[2]) is int,
            "id、lesson 或 line 类型错误")
    return key


def check_annotation(row, item, corpus):
    ident, lesson, line = location(row)
    require(tuple(row) == KEYS, "字段名或顺序不符 SPEC")
    require(location(item) == (ident, lesson, line), "与缺录清单的三元组或次序不符")
    source_path, lines = corpus[lesson]
    require(item["source_path"] == source_path and 1 <= line <= len(lines),
            "原文路径或行号不符")
    original = lines[line - 1]
    require(item["quote"] == original and original.strip(), "清单的整行摘句与原行不符或为空")

    quote, author = row["quote_spans"], row["author_spans"]
    check_spans(quote, len(original), "quote_spans")
    check_spans(author, len(original), "author_spans")
    require(quote == [[0, len(original)]], "整行摘句必须精确定位为一个区间")
    require(all(any(x <= a < b <= y for x, y in quote) for a, b in author),
            "有作者区间未完整落在单个摘句区间内")

    verdict, kind = row["verdict"], row["nonauthor_kind"]
    kept = sum(b - a for a, b in author)
    require((verdict == "clean" and author == quote)
            or (verdict == "trimmed" and 0 < kept < len(original))
            or (verdict == "reject" and not author), "verdict 与区间不符")
    require(isinstance(kind, str) and kind in KINDS and kind != "not_found"
            and (kind == "none") == (verdict == "clean"), "nonauthor_kind 与 verdict／整行摘句不符")
    reason = row["reason"]
    require(isinstance(reason, str) and reason.strip(), "reason 缺失")
    require(verdict == "clean" or reason.strip() != "干净", "非 clean 条目必须交代依据")
    expected_hash = D.sha256("".join(original[a:b] for a, b in author).encode("utf-8")) if author else ""
    require(row["author_text_sha256"] == expected_hash, "author_text_sha256 重算不符")


def check(annotations, missing, corpus):
    require(len(annotations) == len(missing) and missing, "标注条数与缺录清单不符或清单为空")
    require(len({row["id"] for row in missing}) == len(missing), "清单 id 重复")
    require(len({(row["lesson"], row["line"]) for row in missing}) == len(missing), "清单课行重复")
    counts = Counter()
    for n, (row, item) in enumerate(zip(annotations, missing), 1):
        try:
            check_annotation(row, item, corpus)
        except (KeyError, TypeError, ValueError) as exc:
            raise ValueError(f"第 {n} 条（应为 id {item['id']}）：{exc}") from exc
        counts[row["verdict"]] += 1
    return counts


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--annotations", type=Path, default=HERE / "annotations.jsonl")
    args = ap.parse_args()
    try:
        missing = D.jsonl((HERE.parent / "missing_lines.jsonl").read_text(encoding="utf-8"))
        annotations = D.jsonl(args.annotations.read_text(encoding="utf-8"))
        counts = check(annotations, missing, D.load_corpus())
    except (OSError, KeyError, TypeError, ValueError, subprocess.CalledProcessError) as exc:
        print(f"Pass A 自检失败：{exc}", file=sys.stderr)
        return 1
    summary = "、".join(f"{k} {counts[k]}" for k in ("clean", "trimmed", "reject"))
    print(f"Pass A 自检通过：{len(missing)}/{len(missing)}，无遗漏、无重复；{summary}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
