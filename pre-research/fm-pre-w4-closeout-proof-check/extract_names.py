#!/usr/bin/env python3
import re, json, os, glob

DRAFTS_DIR = "/Volumes/AgentStorage/fm/tmp/fm-pre-w4-closeout-proof-check/drafts"
OUT_DIR = "/Volumes/AgentStorage/fm/tmp/fm-pre-w4-closeout-proof-check"

draft_files = ["closeout-2622.md", "closeout-2623.md", "closeout-2624.md", "closeout-2625.md"]

all_names = []
seen = set()

report = {}

for df in draft_files:
    path = os.path.join(DRAFTS_DIR, df)
    text = open(path).read()
    parts = text.split("### 自查表")
    prose = parts[0]
    table = parts[1] if len(parts) > 1 else ""

    prose_names = re.findall(r"`((?:Chan|ChanTest)\.[A-Za-z0-9_.'?]+)`", prose)
    # Exclude file paths like formal_math/... (already excluded by prefix Chan|ChanTest)
    table_rows = re.findall(r"\| `([^`]+)` \| `([^`]+)`:(\d+) \|", table)
    table_names = [r[0] for r in table_rows]

    prose_set = set(prose_names)
    table_set = set(table_names)
    only_in_prose = sorted(prose_set - table_set)
    only_in_table = sorted(table_set - prose_set)

    report[df] = {
        "prose_unique": len(prose_set),
        "table_rows": len(table_rows),
        "only_in_prose": only_in_prose,
        "only_in_table": only_in_table,
        "table_entries": table_rows,
    }
    for n in prose_names + table_names:
        if n not in seen:
            seen.add(n)
            all_names.append(n)

with open(os.path.join(OUT_DIR, "extracted_names.json"), "w") as f:
    json.dump({"all_names": all_names, "per_draft": report}, f, indent=2, ensure_ascii=False)

for df, info in report.items():
    print(f"=== {df} ===")
    print(f"  prose unique: {info['prose_unique']}, table rows: {info['table_rows']}")
    if info["only_in_prose"]:
        print(f"  ONLY IN PROSE: {info['only_in_prose']}")
    if info["only_in_table"]:
        print(f"  ONLY IN TABLE: {info['only_in_table']}")
print(f"Total unique Lean identifiers across 4 drafts: {len(all_names)}")
