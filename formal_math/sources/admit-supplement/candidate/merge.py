#!/usr/bin/env python3
"""合并 #2337 甲、乙两遍独立盲标：作者区间取交集（任一遍剔除的字符都不准入），
再减去 adjudications.json 里按实物审逐条剔除的区间。只读原件，结论现算。
用法（仓库根目录）：python3 -I formal_math/sources/admit-supplement/candidate/merge.py [--check]
"""
import argparse
import collections
import hashlib
import json
import os
import re
from pathlib import Path

CORPUS_BASELINE = "b6a35574ed6db3625da6d18f4e11c8976874ba66b0e888362e1769483f0c0a0d"  # DevSkim: ignore DS173237 语料 SHA-256 基线


def sha256_bytes(b):
    return hashlib.sha256(b).hexdigest()


def corpus_fingerprint(blog_dir):
    names = sorted(f for f in os.listdir(blog_dir) if f.endswith(".md"))
    out = []
    for n in names:
        out.append(sha256_bytes((Path(blog_dir) / n).read_bytes()) + "  " + n + "\n")
    return sha256_bytes("".join(out).encode("utf-8")), len(names)


def load_blog_lines(blog_dir, lesson):
    names = sorted(f for f in os.listdir(blog_dir) if re.match(r"^\d{3}-", f) and f.startswith(lesson + "-"))
    assert len(names) == 1, f"expected 1 lesson file for {lesson}, got {names}"
    return (Path(blog_dir) / names[0]).read_text(encoding="utf-8").split("\n")


def load_jsonl(path):
    with open(path, "r", encoding="utf-8") as f:
        return [json.loads(line) for line in f if line.strip()]


def chars(spans):
    return {i for a, b in spans for i in range(a, b)}


def to_spans(cs):
    out = []
    for i in sorted(cs):
        if out and out[-1][1] == i:
            out[-1][1] = i + 1
        else:
            out.append([i, i + 1])
    return out


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()

    root = Path(__file__).resolve().parents[4]
    supplement_dir = root / "formal_math" / "sources" / "admit-supplement"
    blog_dir = root / "docs" / "chanlun" / "text" / "blog"
    fp_file = root / "formal_math" / "sources" / "admit" / "CORPUS_FINGERPRINT"
    expected_fp = fp_file.read_text(encoding="utf-8").strip().split()[0]
    live_fp, n_files = corpus_fingerprint(blog_dir)
    assert expected_fp == CORPUS_BASELINE == live_fp, f"corpus fingerprint mismatch: {expected_fp} / {live_fp}"

    missing = load_jsonl(supplement_dir / "missing_lines.jsonl")
    pass_a = load_jsonl(supplement_dir / "pass-a" / "annotations.jsonl")
    pass_b = load_jsonl(supplement_dir / "pass-b" / "annotations.jsonl")
    want_ids = [r["id"] for r in missing]
    assert [r["id"] for r in pass_a] == want_ids == [r["id"] for r in pass_b], "id 集合或次序不符"

    adj_path = supplement_dir / "candidate" / "adjudications.json"
    adj = json.loads(adj_path.read_text(encoding="utf-8"))
    blog_cache = {}

    def get_line(lesson, line_no):
        if lesson not in blog_cache:
            blog_cache[lesson] = load_blog_lines(blog_dir, lesson)
        return blog_cache[lesson][line_no - 1]

    cut = {}
    for x in adj["exclude"]:
        row_line = get_line(x["lesson"], x["line"])
        assert row_line[x["span"][0]:x["span"][1]] == x["text"], ("处置区间与原文不符", x["id"])
        cut.setdefault(x["id"], set()).update(range(*x["span"]))
    assert set(cut) <= set(want_ids), "处置了不在表内的 id"

    rows = []
    disputes = []
    for m, a, b in zip(missing, pass_a, pass_b):
        assert (m["lesson"], m["line"]) == (a["lesson"], a["line"]) == (b["lesson"], b["line"]), m["id"]
        assert a["quote_spans"] == b["quote_spans"], ("摘句定位不一致", m["id"])
        line_text = get_line(a["lesson"], a["line"])
        assert line_text == m["quote"], ("清单原文与语料物理行不符", m["id"])
        both = chars(a["author_spans"]) & chars(b["author_spans"])
        assert cut.get(a["id"], set()) <= chars(a["quote_spans"]), ("处置区间不在摘句内", a["id"])
        au = to_spans(both - cut.get(a["id"], set()))
        agree = a["author_spans"] == b["author_spans"]
        text = "".join(line_text[x:y] for x, y in au)
        verdict = "reject" if not au else ("clean" if au == a["quote_spans"] else "trimmed")
        row = {
            "id": a["id"],
            "lesson": a["lesson"],
            "line": a["line"],
            "quote_spans": a["quote_spans"],
            "author_spans": au,
            "verdict": verdict,
            "passes_agree": agree,
            "adjudicated": a["id"] in cut,
            "pass_a": {"verdict": a["verdict"], "kind": a["nonauthor_kind"]},
            "pass_b": {"verdict": b["verdict"], "kind": b["nonauthor_kind"]},
            "author_text_sha256": sha256_bytes(text.encode("utf-8")) if au else "",
        }
        rows.append(row)
        if not agree:
            disputes.append(row["id"])

    rendered = "".join(json.dumps(r, ensure_ascii=False) + "\n" for r in rows)
    out_path = supplement_dir / "candidate" / "supplement_candidate.jsonl"
    if args.check:
        actual = out_path.read_text(encoding="utf-8")
        assert actual == rendered, "supplement_candidate.jsonl 与现算结果不一致"
    else:
        out_path.write_text(rendered, encoding="utf-8")

    counts = dict(collections.Counter(r["verdict"] for r in rows))
    print(f"corpus={live_fp} files={n_files} rows={len(rows)} verdicts={counts} disputes={len(disputes)} dispute_ids={disputes}")


if __name__ == "__main__":
    main()
