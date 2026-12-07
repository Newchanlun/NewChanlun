#!/usr/bin/env python3
"""Compile only modules imported by check_refs.lean into local-build using exclusive CoW packages copy and run Lean #check."""
import os, re, subprocess, sys, time
from pathlib import Path

ROOT = Path("/Volumes/AgentStorage/fm/work/fm-pre-decl-ledger-b")
FM = ROOT / "repo" / "formal_math"
OUT = ROOT / "local-build"
PKGS = ROOT / "packages-cow"
LEAN = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
DRIVER = ROOT / "scripts" / "check_refs.lean"

IMPORT_RE = re.compile(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.]+)", re.M)

def mod_path(mod: str) -> Path:
    return FM / (mod.replace(".", "/") + ".lean")

visited = set()
order = []

def dfs(mod: str):
    if mod in visited:
        return
    p = mod_path(mod)
    if not p.exists():
        return
    visited.add(mod)
    txt = p.read_text(encoding="utf-8")
    for m in IMPORT_RE.finditer(txt):
        dep = m.group(1)
        if dep.startswith(("Chan.", "ChanTest.", "ChanDyn.", "ChanChallenge.", "ChanExplore.")):
            dfs(dep)
    order.append(mod)

for m in IMPORT_RE.finditer(DRIVER.read_text(encoding="utf-8")):
    dfs(m.group(1))

OUT.mkdir(parents=True, exist_ok=True)
lp = [str(OUT)]
for d in sorted(PKGS.glob("*/.lake/build/lib/lean")):
    if d.is_dir():
        lp.append(str(d))
env = os.environ.copy()
env["LEAN_PATH"] = ":".join(lp)

print(f"Building {len(order)} modules into {OUT} using CoW packages {PKGS}...", flush=True)
t_all = time.monotonic()
for mod in order:
    src = mod_path(mod)
    olean = OUT / (mod.replace(".", "/") + ".olean")
    olean.parent.mkdir(parents=True, exist_ok=True)
    if olean.exists() and olean.stat().st_mtime >= src.stat().st_mtime:
        continue
    cmd = [
        str(LEAN),
        "-DautoImplicit=false",
        "-DrelaxedAutoImplicit=false",
        "-R", str(FM),
        "-o", str(olean),
        str(src),
    ]
    p = subprocess.run(cmd, env=env, capture_output=True, text=True)
    if p.returncode != 0:
        print(f"FAIL build {mod}")
        print(p.stdout)
        print(p.stderr)
        sys.exit(p.returncode)
print(f"Built {len(order)} modules in {time.monotonic() - t_all:.1f}s. Running #check driver...", flush=True)

p = subprocess.run([str(LEAN), str(DRIVER)], env=env, capture_output=True, text=True)
(ROOT / "logs/check_refs.log").write_text(p.stdout + p.stderr, encoding="utf-8")
print(f"check_refs exit={p.returncode}, stdout_lines={len(p.stdout.splitlines())}, stderr_lines={len(p.stderr.splitlines())}")
if p.returncode != 0:
    print(p.stdout[-4000:])
    print(p.stderr[-4000:])
    sys.exit(p.returncode)
print("ALL #check PASSED!")
