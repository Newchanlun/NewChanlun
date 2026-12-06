#!/usr/bin/env python3
"""Build required Chan.* modules from baseline formal_math into a private build dir,
using the read-only Mathlib packages cache without writing to it."""
from pathlib import Path
import os, re, subprocess, sys

PKGS = Path("/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages")
LEAN_BIN = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"

def collect_files(src: Path):
    files = {}
    for folder in ("Chan", "ChanTest", "ChanDyn", "ChanChallenge"):
        p = src / folder
        if p.exists():
            for f in p.rglob("*.lean"):
                mod = ".".join(f.relative_to(src).with_suffix("").parts)
                files[mod] = f
    return files

def get_imports(f: Path):
    imps = []
    for line in f.read_text(encoding="utf-8").splitlines():
        s = line.strip()
        if not s or s == "module" or s.startswith("--"):
            continue
        m = re.match(r"^(?:public\s+)?import\s+(?:all\s+)?([\w.]+)", s)
        if m:
            imps.append(m.group(1))
        else:
            break
    return imps

def build_targets(src: Path, out_lib: Path, tmp_dir: Path, targets):
    files = collect_files(src)
    out_lib.mkdir(parents=True, exist_ok=True)
    tmp_dir.mkdir(parents=True, exist_ok=True)
    lean_paths = [str(out_lib)] + [str(p) for p in sorted(PKGS.glob("*/.lake/build/lib/lean"))]
    env = os.environ.copy()
    env["LEAN_PATH"] = ":".join(lean_paths)
    env["TMPDIR"] = str(tmp_dir)
    env["LEAN_NUM_THREADS"] = "2"

    built = set()
    def build_one(mod: str):
        if mod in built or mod not in files:
            return
        f = files[mod]
        for imp in get_imports(f):
            build_one(imp)
        out = out_lib / (mod.replace(".", "/") + ".olean")
        if out.exists() and out.stat().st_mtime >= f.stat().st_mtime:
            # check deps mtime
            deps_ok = True
            for imp in get_imports(f):
                if imp in files:
                    dep_out = out_lib / (imp.replace(".", "/") + ".olean")
                    if not dep_out.exists() or dep_out.stat().st_mtime > out.stat().st_mtime:
                        deps_ok = False
                        break
            if deps_ok:
                built.add(mod)
                return
        out.parent.mkdir(parents=True, exist_ok=True)
        cmd = [
            str(LEAN_BIN),
            "--threads=2",
            "-DwarningAsError=true",
            "-DautoImplicit=false",
            "-R", str(src),
            "-o", str(out),
            str(f),
        ]
        print(f"[build] {mod}", flush=True)
        res = subprocess.run(cmd, cwd=str(src), env=env, capture_output=True, text=True)
        if res.returncode != 0:
            print(f"[FAIL] {mod}\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}", file=sys.stderr)
            sys.exit(res.returncode)
        if res.stdout.strip() or res.stderr.strip():
            print(f"[OUT] {mod}: {res.stdout}{res.stderr}")
        built.add(mod)

    for t in targets:
        build_one(t)

if __name__ == "__main__":
    src = Path(sys.argv[1])
    out_lib = Path(sys.argv[2])
    tmp_dir = Path(sys.argv[3])
    targets = sys.argv[4:]
    build_targets(src, out_lib, tmp_dir, targets)
