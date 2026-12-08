"""在 Orb 的隔离检出中，只编译所需 Chan 模块。"""
from pathlib import Path
import os
import re
import subprocess

here = Path.cwd()
cache = here / ".lake/packages"
out = here / ".lake/build/lib/lean"
paths = [out, *sorted(cache.glob("*/.lake/build/lib/lean"))]
assert (cache / "mathlib/.lake/build/lib/lean").is_dir()
os.environ["LEAN_PATH"] = ":".join(map(str, paths))
lean = ["lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
imports = r"^(?:(?:public|meta) )*import (?:all )?([A-Za-z0-9_.]+)"
targets = ["Chan.Proofs.KlineBasics", "Chan.Proofs.HistoryBasics"]
seen = set()

def compile_local(name):
    if name in seen:
        return
    suffix = name.replace(".", "/")
    local = here / (suffix + ".lean")
    if not local.is_file():
        if any((path / (suffix + ".olean")).is_file() for path in paths[1:]):
            return
        raise RuntimeError(f"缺少预编译导入：{name}")
    for dep in re.findall(imports, local.read_text(), re.M):
        compile_local(dep)
    dest = out / (suffix + ".olean")
    dest.parent.mkdir(parents=True, exist_ok=True)
    print(f"编译仓内模块 {name}", flush=True)
    subprocess.run([*lean, "-o", str(dest), str(local.relative_to(here))], check=True)
    seen.add(name)

for module in targets:
    compile_local(module)
print(f"仓内依赖模块共 {len(seen)} 个。", flush=True)
