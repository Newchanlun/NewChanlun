#!/usr/bin/env python3
import json
import re
from pathlib import Path

REPO = Path("/var/tmp/fm-pre-w4-audit-verify-fm85/repo")
FM = REPO / "formal_math"
DRAFT_REPORT = Path("/var/tmp/fm-pre-w4-audit-verify-fm85/draft/REPORT.md")

# 1. Check Batch A (market/cases-digitized.jsonl) vs 9 kernel cases
market_cases = [json.loads(l)["case_id"] for l in (FM / "sources/cases/fm60a/market/cases-digitized.jsonl").read_text(encoding="utf-8").splitlines() if l.strip()]
kernel_cases = [json.loads(l)["case_id"] for l in (FM / "sources/cases/fm60a/author-statements/kernel-cases.jsonl").read_text(encoding="utf-8").splitlines() if l.strip()]
print("Batch A (12):", sorted(market_cases))
print("Kernel (9):", sorted(kernel_cases))
print("Intersection:", sorted(set(market_cases) & set(kernel_cases)))

# Check if any file under formal_math/sources mentions 011,012,020,021,026,027,028,031,043 as market csv
print("Market csvs:", sorted(p.name for p in (FM / "sources/cases/fm60a/market/windows").glob("*.csv")))

# 2. Check all 72 rows in draft REPORT.md against kernel-cases.jsonl
report_lines = DRAFT_REPORT.read_text(encoding="utf-8").splitlines()
report_rows = []
for l in report_lines:
    m = re.match(r"^\|\s*(\d{3})\s*\|\s*(AS\d+)\s*\|\s*(.+?)\s*\|$", l)
    if m:
        report_rows.append((f"FM60A-{m.group(1)}", m.group(2), m.group(3)))

kc_pairs = []
for l in (FM / "sources/cases/fm60a/author-statements/kernel-cases.jsonl").read_text(encoding="utf-8").splitlines():
    if l.strip():
        rec = json.loads(l)
        for st in rec["author_statements"]:
            kc_pairs.append((rec["case_id"], st["statement_id"]))

report_pairs = [(c, a) for c, a, _ in report_rows]
print(f"REPORT.md table rows: {len(report_pairs)}, kernel-cases.jsonl statements: {len(kc_pairs)}")
print("Exact match of ordered (case_id, AS) pairs:", report_pairs == kc_pairs)
if report_pairs != kc_pairs:
    print("Missing in report:", set(kc_pairs) - set(report_pairs))
    print("Extra in report:", set(report_pairs) - set(kc_pairs))

# 3. Check gate11 script and admit dir
print("\n=== admit & gate11 ===")
print("admit files:", len(list((FM / "sources/admit").rglob("*"))))
g11 = FM / "verification/gate11/check_admit_identity.py"
print("gate11 exists:", g11.exists())
if g11.exists():
    print("\n".join(g11.read_text(encoding="utf-8").splitlines()[:25]))
