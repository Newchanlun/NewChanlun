import re
import subprocess
from pathlib import Path

out = Path(".lake/build/lib/lean")
seen = set()

def build(module):
    if module in seen or not module.startswith("Chan."):
        return
    seen.add(module)
    rel = Path(*module.split("."))
    src = rel.with_suffix(".lean")
    for dependency in re.findall(r"^(?:public |meta |all )*import\s+(\S+)", src.read_text(), re.M):
        build(dependency)
    dest = (out / rel).with_suffix(".olean")
    dest.parent.mkdir(parents=True, exist_ok=True)
    print(module, flush=True)
    subprocess.run(["lean", "-o", str(dest), str(src)], check=True)

for module in ("Chan.Defs.Base.Fractal", "Chan.Defs.Path.History"):
    build(module)
