from pathlib import Path
from graphlib import TopologicalSorter
from concurrent.futures import ThreadPoolExecutor
import re, subprocess, sys
roots = ("Chan.Proofs.OrderIntervals ChanTest.OrderIntervalsWitnesses Chan.Proofs.HistoryBasics "
         "Chan.Proofs.SymmetryBasics Chan.Proofs.SmallModelSegs Chan.Proofs.CutChainBasics "
         "Chan.Proofs.AltBasics ChanTest.Fm10bParity Chan.Proofs.DirectionReadersStructure").split()
out = Path(".lake/build/lib/lean")
roots.extend(sys.argv[1:])
def file(m):
    return Path(*m.split("."))
g={}
def visit(m):
    if m in g: return
    src=file(m).with_suffix(".lean").read_text()
    imports=re.findall(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+((?:Chan|ChanTest)\.[\w.]+)",src,re.M)
    g[m]=imports
    for dep in imports: visit(dep)
for m in roots: visit(m)
t=TopologicalSorter(g)
t.prepare()
def compile(m):
    target=(out/file(m)).with_suffix(".olean")
    target.parent.mkdir(parents=True,exist_ok=True)
    if not target.exists():
        subprocess.run(["lean","-o",str(target),str(file(m).with_suffix(".lean"))],check=True)
    print(m, flush=True)
with ThreadPoolExecutor(max_workers=3) as pool:
    while t.is_active():
        batch=t.get_ready()
        list(pool.map(compile,batch))
        t.done(*batch)
