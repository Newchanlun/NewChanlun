"""只编译本次核验所需的 Chan 模块，不调依赖构建器。"""
import re, subprocess, sys
from pathlib import Path
seen=set()
def build(name):
    if name in seen: return
    assert name.startswith("Chan.")
    seen.add(name)
    f=Path(*name.split(".")).with_suffix(".lean")
    for imp in re.findall(r'^(?:public |private |meta )*import (Chan\.[\w.]+)', f.read_text(), re.M):
        build(imp)
    out=Path(".lake/build/lib/lean") / f.with_suffix(".olean")
    out.parent.mkdir(parents=True, exist_ok=True)
    if not out.exists():
        print(name,flush=True)
        subprocess.run(["lean","-o",out,f],check=True)
for name in sys.argv[1:]: build(name)
