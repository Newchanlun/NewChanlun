from pathlib import Path
import re
wanted={a for a in re.findall(r"^run_meta verifyFrozen `(\S+)",Path("OriginalCompare.lean").read_text(),re.M)}
actual=re.findall(r"^核同 (\S+)$",Path("originals.log").read_text(),re.M)
assert len(actual)==len(set(actual))==149 and set(actual)==wanted
targets=set(re.findall(r"^#print axioms (\S+)$",Path("Axioms.lean").read_text(),re.M))
lines=[re.sub(r"\s+"," ",s).strip() for s in re.split(r"\n(?=')",Path("axioms.log").read_text())]
seen=set(); used=set(); zero=0
for line in lines:
    m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",line)
    assert m,line
    name,ls=m.groups()
    assert name not in seen
    seen.add(name)
    if ls: used.update(ls.split(", "))
    else: zero+=1
assert seen==targets and len(seen)==133
assert used<={"propext","Classical.choice","Quot.sound"}
print("149 项类型核同（133 定理，16 辅助定义另核定义体）")
print("133 项公理核对，",zero,"项无公理，其余公理并集：",", ".join(sorted(used)))
