from pathlib import Path
import re, subprocess, sys
task = Path(__file__).resolve().parent
root = task / "build/formal_math"
out = task / "build/olean"
mods = {}
def visit(m):
    if m in mods: return
    assert m.startswith(("Chan.", "ChanTest."))
    p = Path(m.replace(".", "/")+".lean")
    src = (root/p).read_text()
    for other in re.findall(r"^(?:public |meta )*import\s+([\w.]+)", src, re.M):
        if other.startswith(("Chan.", "ChanTest.")):
            visit(other)
    mods[m]=p
for m in sys.argv[2:]:
    visit(m)
print(f"模块 {len(mods)} 个，源码 {sum((root/p).stat().st_size for p in mods.values())} 字节",flush=True)
if sys.argv[1] == "build":
    for m, p in mods.items():
        obj = out / p.with_suffix(".olean")
        if obj.exists(): continue
        obj.parent.mkdir(parents=True, exist_ok=True)
        print(m,flush=True)
        subprocess.run(["bash",str(task/"lean.sh"),"-R",str(root),"-o",str(obj),str(root/p)],check=True)
