"""只精化本仓模块，不调用 Lake 构建器，不编译外部依赖。"""
from pathlib import Path
import re
import subprocess
import sys

output = Path(".lake/build/lib/lean")
seen = set()
options = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-Dlinter.unusedVariables=true"]
def build(module):
    if module in seen or not module.startswith(("Chan.", "ChanTest.", "ChanDyn.")):
        return
    source = Path(module.replace(".", "/") + ".lean")
    dest = output / source.with_suffix(".olean")
    for dep in re.findall(r"^(?:public )?import (\S+)", source.read_text(), re.M):
        build(dep)
    if not dest.exists() or dest.stat().st_mtime < source.stat().st_mtime:
        dest.parent.mkdir(parents=True, exist_ok=True)
        print(f"构建基线 {module}", flush=True)
        subprocess.run(["lean", *options, "-o", str(dest), str(source)], check=True)
    seen.add(module)
for arg in sys.argv[1:]:
    build(arg)
