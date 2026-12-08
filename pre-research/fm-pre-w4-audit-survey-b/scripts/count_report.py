#!/usr/bin/env python3
import re
from pathlib import Path

report_path = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-survey-b/REPORT.md")
text = report_path.read_text(encoding="utf-8")

# 1. Check em-dashes
for bad in ["——", "—", "–"]:
    cnt = text.count(bad)
    if cnt:
        print(f"WARNING: found {cnt} occurrences of {repr(bad)}")
print("Dash check done.")

# 2. Count table rows
b_counts = {"已有": 0, "缺": 0, "性质上不适用": 0}
app_counts = {"已有": 0, "缺": 0, "性质上不适用": 0}
b_rows = []
app_rows = []

for line in text.splitlines():
    if line.startswith("| B-"):
        cols = [c.strip() for c in line.strip().strip("|").split("|")]
        bid = cols[0]
        verdict = cols[6]
        if verdict.startswith("已有"):
            k = "已有"
        elif verdict.startswith("缺"):
            k = "缺"
        elif verdict.startswith("性质上不适用"):
            k = "性质上不适用"
        else:
            raise ValueError(f"Unknown verdict on {bid}: {verdict}")
        b_counts[k] += 1
        b_rows.append((bid, k))
    elif line.startswith("| #26"):
        cols = [c.strip() for c in line.strip().strip("|").split("|")]
        item = f"{cols[0]} {cols[1]}"
        verdict = cols[2]
        if verdict.startswith("已有"):
            k = "已有"
        elif verdict.startswith("缺"):
            k = "缺"
        elif verdict.startswith("性质上不适用"):
            k = "性质上不适用"
        else:
            raise ValueError(f"Unknown appendix verdict on {item}: {verdict}")
        app_counts[k] += 1
        app_rows.append((item, k))

print(f"B-groups ({len(b_rows)}): {b_counts}")
print(f"Appendix ({len(app_rows)}): {app_counts}")
tot = {k: b_counts[k] + app_counts[k] for k in b_counts}
print(f"Total ({len(b_rows)+len(app_rows)}): {tot}")

# 3. Verify explicit file:line paths exist and line <= file lines
root = Path("/tmp/fm-pre-w4-audit-survey-b-src/unpacked/formal_math")
ref_re = re.compile(r'((?:Chan|ChanTest|ChanDyn|ChanExplore)/[A-Za-z0-9_/]+\.lean):(\d+)')
checked = 0
errors = 0
for m in ref_re.finditer(text):
    rel, lno = m.group(1), int(m.group(2))
    fp = root / rel
    checked += 1
    if not fp.exists():
        print(f"MISSING FILE: {rel}:{lno}")
        errors += 1
        continue
    nlines = len(fp.read_text(encoding="utf-8").splitlines())
    if lno < 1 or lno > nlines:
        print(f"OUT OF RANGE: {rel}:{lno} (max {nlines})")
        errors += 1
print(f"Verified {checked} file:line references, {errors} errors.")
