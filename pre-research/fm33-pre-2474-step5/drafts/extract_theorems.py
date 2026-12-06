#!/usr/bin/env python3
"""Extract verbatim public theorem declarations from Step 5 Lean modules for REPORT.md Chapter 6."""
import re
from pathlib import Path

BASE = Path("/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-step5/NEW4")
FILES = [
    "ChanExplore/D3Stable.lean",
    "ChanExplore/Step5Variants.lean",
    "ChanExplore/SegMin.lean",
    "ChanExplore/SegMinMain.lean",
    "ChanExplore/SegMinAgree.lean",
    "ChanTest/Step5Table26.lean",
    "ChanTest/Step5MainCheck.lean",
    "ChanTest/Step5CompareA.lean",
]

for rel in FILES:
    p = BASE / rel
    lines = p.read_text(encoding="utf-8").splitlines()
    thms = []
    i = 0
    while i < len(lines):
        line = lines[i]
        if re.match(r"^theorem\s+", line):
            start = i + 1
            buf = [line]
            while ":=" not in buf[-1] and i + 1 < len(lines):
                i += 1
                buf.append(lines[i])
            stmt = "\n".join(buf)
            # Strip proof body after ':='
            idx = stmt.find(":=")
            if idx != -1:
                stmt = stmt[:idx].rstrip()
            thms.append((start, stmt))
        i += 1
    print(f"### `{rel}`（公开定理 {len(thms)} 条）\n")
    if not thms:
        print("（本模块仅含定义，无公开定理。）\n")
    else:
        print("```lean")
        for ln, stmt in thms:
            print(f"-- {rel}:{ln}")
            print(stmt)
            print()
        print("```\n")
