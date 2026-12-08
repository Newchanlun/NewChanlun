#!/usr/bin/env python3
import json
import os
import re
from pathlib import Path

REPO = Path("/var/tmp/fm-pre-w4-audit-verify-fm85/repo")
FM = REPO / "formal_math"
BLOG = REPO / "docs/chanlun/text/blog"

print("=== 1. formalization.yaml B-41 .. B-46 ===")
yaml_text = (FM / "formalization.yaml").read_text(encoding="utf-8")
lines = yaml_text.splitlines()
for bid in ["B-41", "B-42", "B-43", "B-44", "B-45", "B-46"]:
    for idx, line in enumerate(lines):
        if re.match(rf"^\s*-\s*id:\s*['\"]?{bid}['\"]?\s*$", line) or re.match(rf"^\s*id:\s*['\"]?{bid}['\"]?\s*$", line):
            print(f"\n--- {bid} (line {idx+1}) ---")
            for j in range(idx, min(idx + 55, len(lines))):
                if j > idx and re.match(r"^\s*-\s*id:\s*", lines[j]):
                    break
                print(f"{j+1}: {lines[j]}")
            break

print("\n=== 2. kernel-cases.jsonl summary ===")
kc_path = FM / "sources/cases/fm60a/author-statements/kernel-cases.jsonl"
kc_records = [json.loads(l) for l in kc_path.read_text(encoding="utf-8").splitlines() if l.strip()]
print(f"Total kernel-cases records: {len(kc_records)}")
total_as = 0
for rec in kc_records:
    cid = rec.get("case_id")
    stmts = rec.get("statements") or rec.get("author_statements") or []
    total_as += len(stmts)
    print(f"  {cid}: keys={list(rec.keys())}, num_stmts={len(stmts)}")
print(f"Total statements: {total_as}")

print("\n=== 3. inventory/cases.jsonl & market/ ===")
inv_path = FM / "sources/cases/fm60a/inventory/cases.jsonl"
inv_records = {json.loads(l)["case_id"]: json.loads(l) for l in inv_path.read_text(encoding="utf-8").splitlines() if l.strip()}
print(f"Total inventory cases: {len(inv_records)}")
cls_path = FM / "sources/cases/fm60a/inventory/classification.jsonl"
cls_records = {json.loads(l)["case_id"]: json.loads(l) for l in cls_path.read_text(encoding="utf-8").splitlines() if l.strip()}
print(f"Total classification cases: {len(cls_records)}")

market_dir = FM / "sources/cases/fm60a/market"
print("market files:", sorted(str(p.relative_to(market_dir)) for p in market_dir.rglob("*") if p.is_file()))

target_ids = [r["case_id"] for r in kc_records] + ["FM60A-006", "FM60A-052", "FM60A-058"]
for cid in target_ids:
    print(f"\n--- Inventory {cid} ---")
    if cid in inv_records:
        print("inv:", json.dumps(inv_records[cid], ensure_ascii=False))
    if cid in cls_records:
        print("cls:", json.dumps(cls_records[cid], ensure_ascii=False))
