#!/usr/bin/env python3
import pathlib, re

p = pathlib.Path("/var/tmp/fm-pre-w4-audit-verify-fm83/repo/formal_math/formalization.yaml")
text = p.read_text(encoding="utf-8")
parts = re.split(r"(?m)^(?=- id: )", text)
wanted = {f"B-{i}" for i in range(15, 24)}
for part in parts:
    m = re.match(r'- id: "([^"]+)"', part)
    if not m or m.group(1) not in wanted:
        continue
    print("=" * 40, m.group(1), "=" * 40)
    in_cite = False
    cites = []
    for ln in part.splitlines():
        if ln.startswith("  citations:"):
            in_cite = True
            continue
        if in_cite:
            if ln.startswith("  ") and not ln.startswith("    "):
                in_cite = False
            else:
                if "cite:" in ln:
                    cites.append(ln.strip())
                continue
        print(ln)
    print("  citations_cites:", cites)
