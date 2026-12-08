import os
import re
import subprocess
import sys
from pathlib import Path

out = Path(".lake/build/lib/lean")
search = tuple(map(Path, os.environ["LEAN_PATH"].split(":")))
compiled = set()

def build(mod):
    if mod in compiled:
        return
    path = Path(*mod.split("."))
    src = path.with_suffix(".lean")
    obj = path.with_suffix(".olean")
    if not src.is_file():
        if not any((root / obj).is_file() for root in search):
            raise SystemExit(f"未预编译的外部导入: {mod}")
        return
    for dep in re.findall(r"(?m)^(?:(?:public|meta) +)*import +(?:all +)?([\w.]+)", src.read_text()):
        build(dep)
    target = out / obj
    if not target.is_file():
        target.parent.mkdir(parents=True, exist_ok=True)
        print("构建", mod, flush=True)
        subprocess.run(["lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                        "-o", str(target), str(src)], check=True)
    compiled.add(mod)

for mod in sys.argv[1:]:
    build(mod)
print("项目模块闭包", len(compiled))
