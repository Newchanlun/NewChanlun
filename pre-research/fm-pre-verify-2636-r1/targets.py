from pathlib import Path
import re, subprocess
base="d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d"
head="3d41ce2a727127a7068b85c2ec1b55c929cd5c78"
root=Path.cwd()
out=root.parent
files=subprocess.check_output(["git","diff","--name-only",base,head]).decode().splitlines()
pats=re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)",re.M)
mods=[p.removeprefix("formal_math/").removesuffix(".lean").replace("/",".") for p in files]
external=set()
seen=set()
def visit(m):
    if m in seen: return
    seen.add(m)
    path=root/"formal_math"/(m.replace(".","/")+".lean")
    if not path.exists():
        if not m.startswith(("Init","Lean","Std")):external.add(m)
        return
    for sub in pats.findall(path.read_text()):visit(sub)
for m in mods:visit(m)
(out/"external").write_text("\n".join(sorted(external))+"\n")
(out/"targets").write_text("\n".join(mods)+"\n")
axs=["import "+m for m in mods]
for m,p in zip(mods,files):
    src=Path(p).read_text()
    ns=re.search(r"^namespace (\S+)",src,re.M).group(1)
    axs+=["#print axioms "+ns+"."+n for n in re.findall(r"^theorem (\w+)",src,re.M)]
(out/"Axioms.lean").write_text("\n".join(axs)+"\n")
print("核对外部导入",*sorted(external),sep="\n")
print("本轮模块",len(mods),"定理",len(axs)-len(mods))

