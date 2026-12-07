#!/usr/bin/env python3
"""Compile the 12 reworked modules and 3 referenced ChanTest modules into local-build using exclusive CoW packages."""
import os, re, subprocess, sys, time
from pathlib import Path

ROOT = Path("/Volumes/AgentStorage/fm/work/fm-pre-2570-rework")
FM = ROOT / "checkout" / "formal_math"
OUT = ROOT / "local-build"
PKGS = ROOT / "packages"
LEAN = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"

TARGETS = [
    "Chan.Proofs.DirectionReadersDefs",
    "Chan.Proofs.DirectionReadersStructure",
    "Chan.Proofs.DirectionReadersReachability",
    "Chan.Proofs.DirectionReadersCoupling",
    "ChanTest.Fm2555StructureWitnesses",
    "ChanTest.Fm2555OscReachabilityWitnesses",
    "ChanTest.Fm2555TrendReachabilityWitnesses",
    "ChanTest.Fm2555CasesWitnesses",
    "ChanTest.Fm2555CouplingWitnesses",
    "ChanTest.Fm2555MatrixAndExtraWitnesses",
    "ChanTest.Fm2555BridgeFramesWitnesses",
    "ChanTest.Fm2555JoinedFrameWitnesses",
    "ChanTest.Fm10bParity",
    "ChanTest.Closeout2320Witnesses",
    "ChanTest.Closeout2322Witnesses",
]
NEW_SET = set(TARGETS[:12])
IMPORT_RE = re.compile(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.]+)", re.M)

def mod_path(mod: str) -> Path:
    return FM / (mod.replace(".", "/") + ".lean")

visited, order = set(), []
def dfs(mod: str):
    if mod in visited:
        return
    p = mod_path(mod)
    if not p.exists():
        return
    visited.add(mod)
    for m in IMPORT_RE.finditer(p.read_text(encoding="utf-8")):
        dep = m.group(1)
        if dep.startswith(("Chan.", "ChanTest.", "ChanDyn.", "ChanChallenge.", "ChanExplore.")):
            dfs(dep)
    order.append(mod)

for t in TARGETS:
    dfs(t)

OUT.mkdir(parents=True, exist_ok=True)
lp = [str(OUT)] + [str(d) for d in sorted(PKGS.glob("*/.lake/build/lib/lean")) if d.is_dir()]
env = os.environ.copy()
env["LEAN_PATH"] = ":".join(lp)

print(f"Total modules to compile: {len(order)} (new: {len(NEW_SET)})", flush=True)
for mod in order:
    src = mod_path(mod)
    olean = OUT / (mod.replace(".", "/") + ".olean")
    olean.parent.mkdir(parents=True, exist_ok=True)
    if olean.exists() and olean.stat().st_mtime >= src.stat().st_mtime and mod not in NEW_SET:
        continue
    cmd = [
        "/usr/bin/time", "-l", str(LEAN),
        "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
        "-Dlinter.unusedVariables=true", "-DwarningAsError=true",
        "-R", str(FM), "-o", str(olean), str(src),
    ]
    t0 = time.monotonic()
    p = subprocess.run(cmd, env=env, capture_output=True, text=True)
    dt = time.monotonic() - t0
    rss_match = re.search(r"(\d+)\s+maximum resident set size", p.stderr)
    rss_mb = int(rss_match.group(1)) / (1024 * 1024) if rss_match else -1.0
    if p.returncode != 0:
        print(f"FAIL {mod} ({dt:.2f}s, MaxRSS={rss_mb:.1f} MiB)")
        print("STDOUT:", p.stdout)
        print("STDERR:", p.stderr)
        sys.exit(p.returncode)
    tag = "NEW " if mod in NEW_SET else "DEP "
    print(f"OK   {tag} {mod:48s} {dt:6.2f}s  MaxRSS={rss_mb:7.1f} MiB", flush=True)
