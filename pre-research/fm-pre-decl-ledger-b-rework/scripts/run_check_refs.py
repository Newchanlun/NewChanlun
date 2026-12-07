#!/usr/bin/env python3
"""Compile only modules imported by check_refs.lean from committed HEAD into local-build using exclusive CoW packages copy and run Lean #check."""
import os, re, subprocess, sys, time
from pathlib import Path

ROOT = Path("/Volumes/AgentStorage/fm/work/fm-pre-decl-ledger-b-rework")
REPO = ROOT / "checkout"
FM = REPO / "formal_math"
OUT = ROOT / "local-build"
PKGS = ROOT / "packages-cow"
LEAN = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
DRIVER = ROOT / "scripts" / "check_refs.lean"

head_sha = subprocess.check_output(["git", "-C", str(REPO), "rev-parse", "HEAD"], text=True).strip()
status = subprocess.check_output(["git", "-C", str(REPO), "status", "--porcelain"], text=True).strip()
assert status == "", f"Working tree not clean: {status}"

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

meta_lines = [f"HEAD={head_sha}", f"MODULE_COUNT={len(order)}"]
print(f"HEAD={head_sha}: building {len(order)} modules into {OUT} using CoW packages {PKGS}...", flush=True)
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
build_sec = time.monotonic() - t_all
meta_lines.append(f"BUILD_SECONDS={build_sec:.1f}")
print(f"Built {len(order)} modules in {build_sec:.1f}s. Running #check driver...", flush=True)

t_chk = time.monotonic()
p = subprocess.run([str(LEAN), str(DRIVER)], env=env, capture_output=True, text=True)
chk_sec = time.monotonic() - t_chk
(ROOT / "logs/check_refs_stdout.log").write_text(p.stdout, encoding="utf-8")
(ROOT / "logs/check_refs_stderr.log").write_text(p.stderr, encoding="utf-8")
(ROOT / "logs/check_refs.log").write_text(p.stdout + p.stderr, encoding="utf-8")
meta_lines.extend([
    f"CHECK_SECONDS={chk_sec:.1f}",
    f"EXIT_CODE={p.returncode}",
    f"STDOUT_LINES={len(p.stdout.splitlines())}",
    f"STDERR_LINES={len(p.stderr.splitlines())}",
])
(ROOT / "logs/check_refs_meta.txt").write_text("\n".join(meta_lines) + "\n", encoding="utf-8")
print("\n".join(meta_lines))
if p.returncode != 0:
    print(p.stdout[-4000:])
    print(p.stderr[-4000:])
    sys.exit(p.returncode)
print("ALL #check PASSED!")
