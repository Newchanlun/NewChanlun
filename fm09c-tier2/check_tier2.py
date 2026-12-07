#!/usr/bin/env python3
"""复核 #2336 第一批候选的工作区字节。退出 0 相符、1 不符、2 无法运行。"""

from hashlib import sha256
import json
import os
from pathlib import Path
import re
import sys

SCHEMA = "fm09c-tier2/v1"
BLOG = Path("docs/chanlun/text/blog")
ADMIT = Path("formal_math/sources/admit")
TIER1 = ADMIT / "candidate/tier1_candidate.jsonl"
PIN = Path("formal_math/verification/gate11/admit_identity.pin")
BATCH = Path("fm09c-tier2/batch1_candidates.jsonl")
FINGERPRINT = "b6a35574ed6db3625da6d18f4e11c8976874ba66b0e888362e1769483f0c0a0d"
TIER1_COUNT = 790
MAX_BATCH = 30
HEX64 = r"[0-9a-f]{64}"
LESSON = r"[0-9]{3}"
ZONES = {"qa", "interlude", "commentary"}
MARKERS = {
    "post_header", "date", "author_byline", "questioner", "answer_separator",
    "next_boundary", "corroboration", "excluded_text",
}


def require(valid, detail):
    if not valid:
        raise ValueError(detail)


def keys(value, fields, name):
    require(type(value) is dict and value.keys() == set(fields.split()), f"{name} 字段不符")


def pattern(value, regex, name):
    require(type(value) is str and re.fullmatch(regex, value), f"{name} 格式不符")


def single_line(value, name):
    require(type(value) is str and value.strip() and all(c not in value for c in "\r\n\0"),
            f"{name} 须为非空单行文字")
    value.encode("utf-8")  # 拒绝 JSON 转义产生的孤立代理码点。


def integer(value, low, high, name):
    require(type(value) is int and low <= value <= high, f"{name} 须为 [{low}, {high}] 内的整数")


def unique_object(pairs):
    out = {}
    for key, value in pairs:
        require(key not in out, f"JSON 键重复：{key}")
        out[key] = value
    return out


def jsonl(data, name, minimum, maximum):
    require(b"\r" not in data and data.endswith(b"\n"), f"{name} 须以 LF 分行并结尾")
    lines = data.decode("utf-8").split("\n")[:-1]
    require(minimum <= len(lines) <= maximum, f"{name} 条数 {len(lines)} 不在 [{minimum}, {maximum}] 内")
    for i, line in enumerate(lines, 1):
        try:
            yield json.loads(line, object_pairs_hook=unique_object)
        except ValueError as exc:
            raise ValueError(f"{name} 第 {i} 行：{exc}") from exc


def load_corpus(root):
    directory = root / BLOG
    require(not directory.is_symlink(), f"{BLOG} 不能是符号链接")
    digest = sha256()
    lessons = {}
    for path in sorted(directory.iterdir(), key=lambda p: os.fsencode(p.name)):
        name = os.fsencode(path.name)
        require(path.is_file() and not path.is_symlink() and name.endswith(b".md")
                and not any(c in name for c in (b"\n", b"\r", b"\\")),
                f"意外语料条目：{path.name}")
        data = path.read_bytes()
        digest.update(sha256(data).hexdigest().encode("ascii") + b"  " + name + b"\n")
        if re.match(r"^[0-9]{3}-", path.name):
            lesson = path.name[:3]
            require(lesson not in lessons, f"同一课多份原文：{lesson}")
            lessons[lesson] = data
    require(digest.hexdigest() == FINGERPRINT, f"工作区语料指纹不符：{digest.hexdigest()}")
    expected = f"{FINGERPRINT}  docs/chanlun/text/blog/*.md\n".encode("ascii")
    require((root / ADMIT / "CORPUS_FINGERPRINT").read_bytes() == expected, "入库语料指纹文件不符")
    return lessons


def load_tier1(root):
    prefix = b" " + TIER1.as_posix().encode("ascii")
    pins = [line.split(b" ", 2) for line in (root / PIN).read_bytes().split(b"\n") if line.endswith(prefix)]
    require(len(pins) == 1 and pins[0][0] == b"100644", "现行身份钉选中找不到唯一的正文区表")
    raw = (root / TIER1).read_bytes()
    require(sha256(raw).hexdigest().encode("ascii") == pins[0][1], "工作区正文区表与现行身份钉选不符")
    return {(r["lesson"], r["line"]) for r in jsonl(raw, TIER1, TIER1_COUNT, TIER1_COUNT)}


def check_context(context, source, target, zone):
    keys(context, "start_line end_line markers", "context")
    first, last = context["start_line"], context["end_line"]
    integer(first, 1, target, "context.start_line")
    integer(last, target, len(source), "context.end_line")
    markers = context["markers"]
    require(type(markers) is list and markers, "context.markers 须为非空数组")
    marker_keys, roles, exclusions = set(), {}, []
    for marker in markers:
        keys(marker, "kind line text", "marker")
        role, line, text = marker["kind"], marker["line"], marker["text"]
        require(type(role) is str and role in MARKERS, "marker.kind 非法")
        integer(line, 1, len(source), "marker.line")
        single_line(text, "marker.text")
        require(text in source[line - 1], f"marker 在第 {line} 行逐字找不到")
        marker_key = role, line, text
        require(marker_key not in marker_keys, "context.markers 重复")
        marker_keys.add(marker_key)
        roles.setdefault(role, []).append(line)
        if role == "next_boundary":
            require(line > last, "next_boundary 必须在该单元结束后")
        elif role not in {"corroboration"}:
            require(first <= line <= last, f"{role} 须在同一上下文单元内")
        if role == "answer_separator" and line == target:
            require(re.fullmatch(r"[=＝-]+", text) and source[line - 1].lstrip().startswith(text),
                    "答语行只允许在行首标问答分隔符")
            start = len(source[line - 1]) - len(source[line - 1].lstrip())
            require(not re.match(r"[=＝-]", source[line - 1][start + len(text):]),
                    "须记录完整的行首问答分隔符")
            exclusions.append((start, start + len(text)))
        if role == "excluded_text" and line == target:
            exclusions.extend((m.start(), m.end()) for m in re.finditer(re.escape(text), source[line - 1]))
    require("next_boundary" in roles or last == len(source), "缺下一单元的可见边界")
    require(roles.keys() & {"author_byline", "corroboration"}, "缺署名或可复核的说话者佐证")
    if zone == "qa":
        require("questioner" in roles and "answer_separator" in roles, "答疑缺问者或问答分隔符")
        require(max(roles["questioner"]) < min(roles["answer_separator"])
                and max(roles["answer_separator"]) <= target, "问答锚点须按问者、分隔符、答语排列")
    else:
        require("post_header" in roles and "date" in roles, "独立帖缺帖头或日期")
        require(max(roles["post_header"] + roles["date"]) < target, "帖头与日期须在摘句之前")
    return exclusions


def spans(value, length, name):
    require(type(value) is list and value, f"{name} 须为非空数组")
    out = []
    for span in value:
        require(type(span) is list and len(span) == 2, f"{name} 的每段须为 [start, end]")
        a, b = span
        integer(a, 0, length - 1, f"{name} 起点")
        integer(b, a + 1, length, f"{name} 终点")
        require(not out or out[-1][1] < a, f"{name} 须递增、不重叠；相邻区间写作一段")
        out.append((a, b))
    return out


def byte_slices(raw_line, text, intervals):
    offsets = [0]
    for char in text:
        offsets.append(offsets[-1] + len(char.encode("utf-8")))
    return [raw_line[offsets[a]:offsets[b]] for a, b in intervals]


def check_demands(items, text, author):
    require(type(items) is list and items, "demands 须为非空数组")
    coverage, seen = set(), set()
    for demand in items:
        require(type(demand) is dict, "demand 须为对象")
        kind = demand.get("kind")
        if kind == "declaration_package":
            keys(demand, "kind revision package source_line quote", "demand")
            pattern(demand["package"], r"B-[1-9][0-9]*", "package")
            integer(demand["source_line"], 1, sys.maxsize, "source_line")
            locator = demand["package"], demand["source_line"]
        elif kind == "literal":
            keys(demand, "kind revision file declaration source_line quote", "demand")
            pattern(demand["file"], r"[A-Za-z][A-Za-z0-9]*\.lean", "file")
            single_line(demand["declaration"], "declaration")
            integer(demand["source_line"], 1, sys.maxsize, "source_line")
            locator = demand["file"], demand["source_line"], demand["declaration"]
        elif kind == "kernel_case":
            keys(demand, "kind revision case_id cite_index statement_ids quote", "demand")
            pattern(demand["case_id"], r"FM60A-[0-9]{3}", "case_id")
            integer(demand["cite_index"], 0, sys.maxsize, "cite_index")
            statements = demand["statement_ids"]
            require(type(statements) is list and statements, "statement_ids 须为非空数组")
            for statement in statements:
                pattern(statement, r"AS[1-9][0-9]*", "statement_id")
            require(len(set(statements)) == len(statements), "statement_ids 重复")
            locator = demand["case_id"], demand["cite_index"]
        else:
            raise ValueError("demand.kind 非法")
        pattern(demand["revision"], r"[0-9a-f]{40}", "demand.revision")
        quote = demand["quote"]
        single_line(quote, "demand.quote")
        identity = kind, demand["revision"], locator, quote
        require(identity not in seen, "demand 重复")
        seen.add(identity)
        # 出现位置不唯一时，由作者区间消歧；仍有两处命中则拒收。
        matches = [
            (i, i + len(quote))
            for a, b in author
            for i in range(a, b - len(quote) + 1)
            if text.startswith(quote, i)
        ]
        require(len(matches) == 1, "需求摘句须唯一、连续地落在一个作者区间内")
        coverage.update(range(*matches[0]))
    require(coverage == {i for a, b in author for i in range(a, b)},
            "作者区间含未被实际需求摘句覆盖的字符")


def check_row(row, corpus, tier1, seen):
    keys(row, "schema corpus_fingerprint lesson line zone context speaker_basis quote_spans "
              "author_spans author_text_sha256 demands", "候选")
    require(row["schema"] == SCHEMA, "schema 不符")
    require(row["corpus_fingerprint"] == FINGERPRINT, "条目语料指纹不符")
    lesson, line, zone = row["lesson"], row["line"], row["zone"]
    pattern(lesson, LESSON, "lesson")
    require(lesson in corpus, "课号在语料中不存在")
    raw_lines = corpus[lesson].split(b"\n")
    if not raw_lines[-1]:
        raw_lines.pop()
    integer(line, 1, len(raw_lines), "line")
    address = lesson, line
    require(address not in tier1, "课行与 790 条正文区准入表冲突")
    require(address not in seen, "批内课行重复")
    require(type(zone) is str and zone in ZONES, "zone 非法")
    source = [raw.decode("utf-8") for raw in raw_lines]
    boundaries = [i for i, text in enumerate(source, 1) if "↑正文" in text]
    require(not boundaries or line > boundaries[0], "课行位于正文界标或界标之前")
    raw_line, text = raw_lines[line - 1], source[line - 1]
    excluded = check_context(row["context"], source, line, zone)
    single_line(row["speaker_basis"], "speaker_basis")
    quotes = spans(row["quote_spans"], len(text), "quote_spans")
    author = spans(row["author_spans"], len(text), "author_spans")
    require(all(any(x <= a and b <= y for x, y in quotes) for a, b in author),
            "每段 author_spans 须完整落在一段 quote_spans 内")
    require(all(b <= x or y <= a for a, b in author for x, y in excluded),
            "作者区间与标出的排除文字重叠")
    quote_bytes, author_bytes = (byte_slices(raw_line, text, intervals) for intervals in (quotes, author))
    for intervals, parts in ((quotes, quote_bytes), (author, author_bytes)):
        require(parts == [text[a:b].encode("utf-8") for a, b in intervals], "UTF-8 逐段回建失败")
    pattern(row["author_text_sha256"], HEX64, "author_text_sha256")
    require(sha256(b"".join(author_bytes)).hexdigest() == row["author_text_sha256"], "作者文字 SHA-256 不符")
    check_demands(row["demands"], text, author)
    seen.add(address)


def check(root):
    corpus = load_corpus(root)
    tier1 = load_tier1(root)
    seen = set()
    for i, row in enumerate(jsonl((root / BATCH).read_bytes(), BATCH, 1, MAX_BATCH), 1):
        try:
            check_row(row, corpus, tier1, seen)
        except ValueError as exc:
            address = f"{row.get('lesson')}:{row.get('line')}" if isinstance(row, dict) else "?"
            raise ValueError(f"{BATCH}:{i} ({address})：{exc}") from exc
    return len(seen)


def main():
    if len(sys.argv) != 1:
        print("用法：python3 -I fm09c-tier2/check_tier2.py", file=sys.stderr)
        return 2
    try:
        count = check(Path(__file__).resolve().parents[1])
    except OSError as exc:
        print(f"无法运行：{exc}", file=sys.stderr)
        return 2
    except ValueError as exc:
        print(f"不符：{exc}", file=sys.stderr)
        return 1
    print(f"FM-09c 机检通过：{count} 条候选，语料指纹与作者字节相符，与 {TIER1_COUNT} 条正文区零冲突。")
    return 0


if __name__ == "__main__":
    sys.exit(main())
