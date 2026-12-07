"""按原命题和战术区间关联 Lean 的失败诊断。"""
import re
from collections import defaultdict
from pathlib import Path
source = Path("Probes.lean").read_text().splitlines()
errors = [int(m[1]) for m in re.finditer(r"^.*?Probes\.lean:(\d+):\d+: error:",Path("probes.log").read_text(),re.M)]
tags = [(i,line[3:].split()) for i,line in enumerate(source,1) if re.fullmatch(r"-- \w+ (rfl|decide|simp|omega|grind|aesop)",line)]
assert len(tags) == 72 and min(errors)>tags[0][0]
rows=defaultdict(list)
for idx,(start,(name,tac)) in enumerate(tags):
    end=tags[idx+1][0] if idx+1<len(tags) else len(source)+1
    rows[name].append((tac,not any(start<=e<end for e in errors)))
for name,tacs in rows.items():
    print(name, "；".join(t+("：证完" if p else "：未证完") for t,p in tacs))
