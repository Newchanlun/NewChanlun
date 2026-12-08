#!/usr/bin/env python3
import json
from pathlib import Path

root = Path("/tmp/fm-pre-w4-audit-survey-b-src/unpacked/formal_math")
kc = root / "sources/cases/fm60a/author-statements/kernel-cases.jsonl"
lines = [json.loads(l) for l in kc.read_text(encoding="utf-8").splitlines() if l.strip()]
print(f"kernel-cases.jsonl: {len(lines)} cases")
for c in lines:
    cid = c["case_id"]
    stmts = [s["statement_id"] for s in c["author_statements"]]
    print(f"  {cid}: group={c['group']}, stmts={len(stmts)} ({stmts[0]}..{stmts[-1]}), target_concepts={c.get('target_concepts')}")
    if cid in ("FM60A-026", "FM60A-043"):
        for s in c["author_statements"]:
            if cid == "FM60A-026" and s["statement_id"] == "AS6":
                print(f"    [FM60A-026 AS6]: {s['statement']}")
            if cid == "FM60A-043":
                print(f"    [FM60A-043 {s['statement_id']}]: {s['statement'][:150]}")

md = root / "sources/cases/fm60a/market/cases-digitized.jsonl"
mlines = [json.loads(l) for l in md.read_text(encoding="utf-8").splitlines() if l.strip()]
print(f"\ncases-digitized.jsonl: {len(mlines)} cases -> {[x['case_id'] for x in mlines]}")
