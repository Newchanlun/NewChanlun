import os
from pathlib import Path
import re
import subprocess
import sys

root = Path.cwd()
libs = [p / ".lake/build/lib/lean" for p in sorted(Path(".lake/packages").iterdir())]
libs = [p.resolve() for p in libs if p.is_dir()]
local = (root / ".lake/build/lib/lean").resolve()
os.environ["LEAN_PATH"] = os.pathsep.join(map(str, [local, *libs]))
seen = set()

def build(module):
    if module in seen:
        return
    seen.add(module)
    name = Path(*module.split("."))
    if not module.startswith(("Chan.", "ChanTest.")):
        if not module.startswith(("Init", "Lean", "Std", "Lake")) and not any(
            (base / name.with_suffix(".olean")).is_file() for base in libs
        ):
            raise SystemExit(f"缺少外部预编译依赖：{module}；停止，不编译外部源码")
        return
    src = root / name.with_suffix(".lean")
    out = local / name.with_suffix(".olean")
    if out.is_file():
        return
    for dep in re.findall(r"(?m)^(?:public |private )?import (?:all )?(\S+)", src.read_text()):
        build(dep)
    out.parent.mkdir(parents=True, exist_ok=True)
    print(f"编译本地模块 {module}", flush=True)
    subprocess.run(["lean", "-o", str(out), str(src.relative_to(root))], check=True)

for arg in sys.argv[1:]:
    if arg.endswith(".lean"):
        path = Path(arg)
        for dep in re.findall(r"(?m)^(?:public |private )?import (?:all )?(\S+)", path.read_text()):
            build(dep)
        print(f"检查 {path.name}", flush=True)
        subprocess.run(["lean", str(path)], check=True)
    else:
        build(arg)
