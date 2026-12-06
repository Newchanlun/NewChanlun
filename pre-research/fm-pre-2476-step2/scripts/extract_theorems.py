#!/usr/bin/env python3
from pathlib import Path
import re

root = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2476-step2/formal_math/ChanExplore/CleanSplit2476")
mods = ["Defs.lean", "Laws.lean", "Relations.lean", "Witnesses.lean", "CrossCheck.lean"]

for fn in mods:
    p = root / fn
    if not p.exists():
        continue
    lines = p.read_text(encoding="utf-8").splitlines()
    print(f"### 模块 `ChanExplore.CleanSplit2476.{p.stem}` (`formal_math/ChanExplore/CleanSplit2476/{fn}`)\n")
    out_buf = []
    i = 0
    cnt = 0
    while i < len(lines):
        line = lines[i]
        if re.match(r"^(theorem|lemma)\s+", line):
            cnt += 1
            buf = [line]
            while i < len(lines):
                cur = lines[i]
                if ":= by" in cur:
                    buf[-1] = cur.split(":= by")[0].rstrip()
                    break
                if cur.rstrip().endswith(":="):
                    buf[-1] = cur.rstrip()[:-2].rstrip()
                    break
                if i + 1 < len(lines) and re.match(r"^\s*\|\s+", lines[i + 1]):
                    break
                i += 1
                if i < len(lines):
                    buf.append(lines[i])
            out_buf.append("\n".join(buf))
        i += 1
    if cnt == 0:
        print("（本模块仅包含定义，不含公开定理。）\n")
    else:
        print(f"共 {cnt} 条公开定理：\n")
        print("```lean")
        print("\n\n".join(out_buf))
        print("```\n")
