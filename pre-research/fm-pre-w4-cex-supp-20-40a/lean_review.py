#!/usr/bin/env python3
"""只编检出内传递导入，外部包只读预编译产物。"""
import os
import re
import subprocess
import sys
from pathlib import Path

root = Path.cwd()
task = root.parent.parent
lib = root / ".lake/build/lib/lean"
lib.mkdir(parents=True, exist_ok=True)
env = os.environ.copy()
env["LEAN_PATH"] = str(lib) + ":" + env.get("LEAN_PATH", "")
imports = re.compile(r"^(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?([\w.]+)", re.M)
built = set()
lean = ["lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-Dlinter.unusedVariables=true"]

def build(name):
    if name in built:
        return
    stem = name.replace(".", "/")
    src = root / (stem + ".lean")
    if not src.is_file():
        return
    for dep in imports.findall(src.read_text()):
        build(dep)
    olean = lib / (stem + ".olean")
    olean.parent.mkdir(parents=True, exist_ok=True)
    print("编译仓内模块", name, flush=True)
    subprocess.run([*lean, "-o", str(olean), str(src)], env=env, check=True)
    built.add(name)

if sys.argv[1] == "build":
    for module in ["Chan.Proofs.CenterBasics", "Chan.Proofs.SymmetryBasics",
                   "Chan.Proofs.ProxyKernel", "ChanTest.ProxyKernelWitnesses"]:
        build(module)
else:
    raise SystemExit(subprocess.call([*lean, "-R", str(task), *sys.argv[1:]], env=env))
