#!/usr/bin/env python3
import os
import re
import subprocess
import sys
from pathlib import Path

D = Path(__file__).resolve().parent
S = D / "build" / "formal_math"
O = D / "build" / "olean"
O.mkdir(parents=True, exist_ok=True)
K = Path("/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages")

lean_paths = [str(O)] + [str(p) for p in sorted(K.glob("*/.lake/build/lib/lean"))]
env = os.environ | {
    "LEAN_PATH": ":".join(lean_paths),
    "ELAN_TOOLCHAIN": (S / "lean-toolchain").read_text().strip(),
}

def build_module(mod_name: str):
    rel = Path(*mod_name.split("."))
    out = (O / rel).with_suffix(".olean")
    if out.exists():
        return
    src = (S / rel).with_suffix(".lean")
    if not src.exists():
        src = (D / rel).with_suffix(".lean")
        if not src.exists():
            raise FileNotFoundError(f"Module source not found for {mod_name}")
        cwd = D
    else:
        cwd = S
    for dep in re.findall(r"^(?:public |private )?import ((?:Chan|ChanTest|ChanDyn|Research2555)(?:\.\w+)*)", src.read_text(), re.M):
        build_module(dep)
    out.parent.mkdir(parents=True, exist_ok=True)
    cmd = ["lean", "-DautoImplicit=false", "-DwarningAsError=true", "-o", str(out), str(src)]
    subprocess.run(cmd, env=env, cwd=cwd, check=True)

def build_file(path: Path, emit_olean: bool = False):
    src = path.resolve()
    text = src.read_text()
    for dep in re.findall(r"^(?:public |private )?import ((?:Chan|ChanTest|ChanDyn|Research2555)(?:\.\w+)*)", text, re.M):
        build_module(dep)
    cmd = ["lean", "-DautoImplicit=false", "-DwarningAsError=true"]
    if emit_olean:
        rel = src.relative_to(D)
        out = (O / rel).with_suffix(".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        cmd += ["-o", str(out)]
    cmd.append(str(src))
    res = subprocess.run(cmd, env=env, cwd=D)
    sys.exit(res.returncode)

if __name__ == "__main__":
    emit = False
    args = sys.argv[1:]
    if args and args[0] == "--olean":
        emit = True
        args = args[1:]
    if not args:
        print("Usage: runlean.py [--olean] <file.lean>", file=sys.stderr)
        sys.exit(2)
    build_file(Path(args[0]), emit_olean=emit)
