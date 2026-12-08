from pathlib import Path
import os
import re
import subprocess

root = Path(os.environ["LEAN_PATH"].split(":")[0])
seen = set()
build = []
ext = [Path(p) for p in os.environ["LEAN_PATH"].split(":")[1:]]

def visit(mod):
    if mod in seen:
        return
    seen.add(mod)
    p = Path(*mod.split("."))
    src = p.with_suffix(".lean")
    if not src.is_file():
        if not any((base / p.with_suffix(".olean")).is_file() for base in ext):
            raise SystemExit(f"预编译依赖缺失：{mod}")
        return
    for line in src.read_text().splitlines():
        m = re.fullmatch(r"(?:public |meta |all )*import +(?:all +)?([\w.]+)\s*", line)
        if m:
            visit(m[1])
    out = root / p.with_suffix(".olean")
    out.parent.mkdir(parents=True, exist_ok=True)
    print(f"本地模块：{mod}", flush=True)
    subprocess.run(["lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                    "-o", str(out), str(src)], check=True)
    build.append(mod)

visit("ChanTest.StructImpulseWitnesses")
print(f"构建通过：{len(build)} 个项目本地模块，外部依赖全用预编译产物")
