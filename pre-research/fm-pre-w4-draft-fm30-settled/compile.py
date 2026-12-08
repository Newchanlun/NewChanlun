"""只编译任务所需的仓内模块，不从源码构建依赖。"""
from pathlib import Path
import os
import re
import subprocess

here = Path.cwd()
cache = here / ".lake/packages"
out = here / ".lake/build/lib/lean"
paths = sorted(cache.glob("*/.lake/build/lib/lean"))
assert (cache / "mathlib/.lake/build/lib/lean").is_dir()
os.environ["LEAN_PATH"] = ":".join(map(str, [out, *paths]))
lean = ["lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
imports = r"^(?:(?:public|meta) )*import (?:all )?([A-Za-z0-9_.]+)"
seen = set()


def compile_local(name):
    if name in seen:
        return
    suffix = name.replace(".", "/")
    local = here / (suffix + ".lean")
    if not local.is_file():
        if any((path / (suffix + ".olean")).is_file() for path in paths):
            return
        raise RuntimeError(f"缺少预编译导入：{name}")
    for dep in re.findall(imports, local.read_text(), re.M):
        compile_local(dep)
    dest = out / (suffix + ".olean")
    dest.parent.mkdir(parents=True, exist_ok=True)
    print(f"编译 {name}", flush=True)
    subprocess.run([*lean, "-o", str(dest), str(local.relative_to(here))], check=True)
    seen.add(name)


compile_local("ChanTest.Fm30SettledWitnesses")
print(f"仓内模块共 {len(seen)} 个，两份草稿检查退出 0。", flush=True)
