#!/usr/bin/env python3
import json
import re
from pathlib import Path

REPO = Path("/var/tmp/fm-pre-w4-audit-verify-fm85/repo")
FM = REPO / "formal_math"
BLOG = REPO / "docs/chanlun/text/blog"

blog_lines = {}
blog_body_end = {}
for p in sorted(BLOG.glob("*.md")):
    m = re.match(r"^(\d{3})-", p.name)
    if m:
        num = m.group(1)
        ls = p.read_text(encoding="utf-8").splitlines()
        blog_lines[num] = ls
        end_line = next((idx for idx, l in enumerate(ls, 1) if "↑正文" in l), None)
        blog_body_end[num] = end_line

kc_path = FM / "sources/cases/fm60a/author-statements/kernel-cases.jsonl"
kc_records = [json.loads(l) for l in kc_path.read_text(encoding="utf-8").splitlines() if l.strip()]

for rec in kc_records:
    cid = rec["case_id"]
    print(f"\n==================== {cid} ====================")
    print("real_market_dependency:", json.dumps(rec.get("real_market_dependency"), ensure_ascii=False))
    print("base_and_pen:", json.dumps(rec.get("base_and_pen"), ensure_ascii=False))
    cites = rec.get("cites", [])
    for ci, c in enumerate(cites):
        lesson = str(c["lesson"]).zfill(3)
        line_no = c["line"]
        ls = blog_lines[lesson]
        actual = ls[line_no - 1]
        in_line = c["quote"] in actual
        body_end = blog_body_end[lesson]
        before = body_end is not None and line_no < body_end
        starts_note = bool(re.match(r"^\s*[（(](?:娇?注|编者注)[:：]", actual))
        inline_in_quote = bool(re.search(r"[（(](?:娇?注|编者注)[:：]", c["quote"]))
        inline_in_line = bool(re.search(r"[（(](?:娇?注|编者注)[:：]", actual))
        print(f"  cite[{ci}] {lesson}:{line_no} (body_end={body_end}, before={before}, zone={c.get('zone')}, speaker={c.get('speaker')}, verbatim={in_line}, start_note={starts_note}, q_note={inline_in_quote}, l_note={inline_in_line})")
        print(f"    quote: {c['quote']}")
    for st in rec.get("author_statements", []):
        print("  STMT:", json.dumps(st, ensure_ascii=False))
