#!/usr/bin/env python3
from pathlib import Path
import re, subprocess, sys, time

ROOT = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2493-dual-audit")
LEAN_SH = ROOT / "scripts" / "lean.sh"

def collect_files(src: Path):
    files = {}
    for folder in ("Chan", "ChanTest", "ChanDyn", "ChanChallenge", "ChanExplore"):
        p = src / folder
        if p.exists():
            for f in p.rglob("*.lean"):
                mod = ".".join(f.relative_to(src).with_suffix("").parts)
                files[mod] = f
    for top in ("Chan.lean", "ChanExplore.lean"):
        f = src / top
        if f.exists():
            files[f.stem] = f
    return files

def build_mode(mode: str, targets, keep_going=False, force=False):
    src = ROOT / mode
    lib = ROOT / "build" / f"{mode}-lib"
    files = collect_files(src)
    visited = set()
    failed = {}
    blocked = set()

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

    def needs_build(mod, f, out):
        if not out.exists():
            return True
        out_m = out.stat().st_mtime
        if f.stat().st_mtime > out_m:
            return True
        for imp in get_imports(f):
            if imp in files:
                imp_out = (lib / files[imp].relative_to(src)).with_suffix(".olean")
                if not imp_out.exists() or imp_out.stat().st_mtime > out_m:
                    return True
        return False

    def build(mod):
        if mod in visited or mod in failed or mod in blocked:
            return mod not in failed and mod not in blocked
        f = files[mod]
        dep_ok = True
        for imp in get_imports(f):
            if imp in files:
                if not build(imp):
                    dep_ok = False
        if not dep_ok:
            blocked.add(mod)
            print(f"[BLOCKED] {mod}", flush=True)
            return False
        out = (lib / f.relative_to(src)).with_suffix(".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        if force or needs_build(mod, f, out):
            t0 = time.time()
            print(f"[BUILD] {mod}", flush=True)
            cmd = [
                str(LEAN_SH), mode,
                "-D", "autoImplicit=false",
                "-D", "relaxedAutoImplicit=false",
                "-D", "linter.unusedVariables=true",
                "-D", "warningAsError=true",
                "-o", str(out),
                str(f.relative_to(src)),
            ]
            proc = subprocess.run(cmd, capture_output=True, text=True)
            dt = time.time() - t0
            if proc.returncode != 0:
                failed[mod] = (proc.stdout + proc.stderr).strip()
                print(f"[FAIL] {mod} ({dt:.2f}s)", flush=True)
                if not keep_going:
                    print(failed[mod], flush=True)
                    sys.exit(proc.returncode)
                return False
            print(f"[OK] {mod} ({dt:.2f}s)", flush=True)
        visited.add(mod)
        return True

    mods = targets if targets else sorted(files.keys())
    for m in mods:
        if m not in files:
            raise SystemExit(f"Unknown module in {mode}: {m}")
        build(m)
    print(f"SUMMARY mode={mode} ok={len(visited)} failed={len(failed)} blocked={len(blocked)}", flush=True)
    if failed:
        print("=== FAILED DETAILS ===", flush=True)
        for m in sorted(failed):
            print(f"--- MODULE {m} ---", flush=True)
            print(failed[m], flush=True)
    return 0 if not failed and not blocked else 1

if __name__ == "__main__":
    args = sys.argv[1:]
    mode = args[0] if args else "baseline"
    rest = args[1:]
    keep_going = "--keep-going" in rest
    force = "--force" in rest
    targets = [a for a in rest if a not in ("--keep-going", "--force")]
    sys.exit(build_mode(mode, targets, keep_going=keep_going, force=force))
