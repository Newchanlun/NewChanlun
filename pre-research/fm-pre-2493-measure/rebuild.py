#!/usr/bin/env python3
from pathlib import Path
import re, subprocess, sys, time

root = Path(__file__).resolve().parent
src = root / "formal_math"
lib = root / "private-lib"

# Only build requested targets or default Chan + ChanExplore
targets_arg = sys.argv[1:] if len(sys.argv) > 1 else []

files = {}
for folder in ("Chan", "ChanTest", "ChanExplore"):
    p = src / folder
    if p.exists():
        for f in p.rglob("*.lean"):
            mod = ".".join(f.relative_to(src).with_suffix("").parts)
            files[mod] = f
for top in ("Chan.lean", "ChanExplore.lean"):
    f = src / top
    if f.exists():
        files[f.stem] = f

visited = set()

def needs_build(mod, f, out):
    if not out.exists():
        return True
    out_m = out.stat().st_mtime
    if f.stat().st_mtime > out_m:
        return True
    for imp in re.findall(r"^(?:public\s+)?import\s+([\w.]+)", f.read_text(encoding="utf-8"), re.M):
        if imp in files:
            imp_out = (lib / files[imp].relative_to(src)).with_suffix(".olean")
            if not imp_out.exists() or imp_out.stat().st_mtime > out_m:
                return True
    return False

def build(mod, force=False):
    if mod in visited:
        return
    f = files[mod]
    for imp in re.findall(r"^(?:public\s+)?import\s+([\w.]+)", f.read_text(encoding="utf-8"), re.M):
        if imp in files:
            build(imp, force=force)
    out = (lib / f.relative_to(src)).with_suffix(".olean")
    out.parent.mkdir(parents=True, exist_ok=True)
    if force or needs_build(mod, f, out):
        t0 = time.time()
        print(f"[BUILD] {mod}", flush=True)
        cmd = [
            str(root / "lean.sh"),
            "-D", "autoImplicit=false",
            "-D", "relaxedAutoImplicit=false",
            "-D", "linter.unusedVariables=true",
            "-D", "warningAsError=true",
            "-o", str(out),
            str(f.relative_to(src)),
        ]
        subprocess.run(cmd, check=True)
        dt = time.time() - t0
        print(f"[OK] {mod} ({dt:.2f}s)", flush=True)
    visited.add(mod)

force = "--force" in targets_arg
mods = [a for a in targets_arg if a != "--force"]
if not mods:
    mods = sorted(m for m in files if m == "Chan" or m.startswith("Chan.") or m.startswith("ChanExplore."))

for m in mods:
    if m not in files:
        raise SystemExit(f"Unknown module: {m}")
    build(m, force=force)
print(f"DONE: {len(visited)} modules up to date.", flush=True)
