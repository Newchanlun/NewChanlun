"""在基线检出内只编译起草文件用到的 Chan 模块；外部依赖只读现成编译产物。"""
import pathlib
import re
import subprocess
import sys

done = set()

def run(src, *args):
    print("lake env lean", *args, src, flush=True)
    subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", *args, str(src)], check=True)

def visit(src):
    for mod in re.findall(r"^(?:(?:public|private|meta|all) )*import (?:all )?([A-Za-z0-9_.]+)",
                          src.read_text(), re.M):
        if not mod.startswith("Chan."):
            continue
        if mod in done:
            continue
        dep = pathlib.Path(mod.replace(".", "/") + ".lean")
        if not dep.is_file():
            raise FileNotFoundError(dep)
        out = pathlib.Path(".lake/build/lib/lean") / dep.with_suffix(".olean")
        if not out.is_file() or out.stat().st_mtime < dep.stat().st_mtime:
            visit(dep)
            out.parent.mkdir(parents=True, exist_ok=True)
            run(dep, "-o", str(out))
        done.add(mod)

for arg in sys.argv[1:]:
    path = pathlib.Path(arg)
    visit(path)
    run(path)
