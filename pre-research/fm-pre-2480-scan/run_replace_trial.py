#!/usr/bin/env python3
"""
在独立副本 build/replace_trial/ 中替换 CarryNine.lean 中 firstBreakOrExpand? 的外层循环为
[z.stop - 1, z.stop]，记录 diff patch，并按拓扑序编译全部内容模块（遇到失败不停，精确记录
直接失败与因依赖跳过的模块）。
"""
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2480-scan")
TRIAL = ROOT / "build" / "replace_trial"
SRC = TRIAL / "formal_math"
LIB = TRIAL / "private-lib"
TMP = TRIAL / "tmp_work"
PKGS = Path("/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages")
LEAN_BIN = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
COMMIT = "405fb24662acd41e689149b9f3dd318ab6b2e6e9"
LOGS = ROOT / "logs"

def setup_trial():
    if TRIAL.exists():
        shutil.rmtree(TRIAL)
    TRIAL.mkdir(parents=True, exist_ok=True)
    LIB.mkdir(parents=True, exist_ok=True)
    TMP.mkdir(parents=True, exist_ok=True)
    cmd = f'git -C /Users/silencehan/Projects/NewChanlun archive {COMMIT} formal_math | tar -x -C "{TRIAL}"'
    subprocess.run(cmd, shell=True, check=True)

    cn = SRC / "Chan/Defs/Level/CarryNine.lean"
    orig = cn.read_text(encoding="utf-8")
    old_block = (
        "    let start := z.stop - 1\n"
        "    ((List.range (xs.length - start)).map (start + ·)).findSome? fun k => do"
    )
    new_block = "    [z.stop - 1, z.stop].findSome? fun k => do"
    assert orig.count(old_block) == 1, f"Expected 1 occurrence of target block, found {orig.count(old_block)}"
    patched = orig.replace(old_block, new_block, 1)
    cn.write_text(patched, encoding="utf-8")

    # Save unified diff patch against baseline
    orig_file = ROOT / "formal_math/Chan/Defs/Level/CarryNine.lean"
    diff_res = subprocess.run(
        ["diff", "-u", str(orig_file), str(cn)],
        capture_output=True, text=True
    )
    (LOGS / "replace-trial.patch").write_text(diff_res.stdout, encoding="utf-8")
    print("Wrote logs/replace-trial.patch", flush=True)

def collect_modules():
    files = {}
    for folder in ("Chan", "ChanTest", "ChanExplore", "ChanDyn", "ChanChallenge"):
        p = SRC / folder
        if p.exists():
            for f in p.rglob("*.lean"):
                mod = ".".join(f.relative_to(SRC).with_suffix("").parts)
                files[mod] = f
    for top in ("Chan.lean", "ChanExplore.lean"):
        f = SRC / top
        if f.exists():
            files[f.stem] = f
    return files

def get_imports(mod: str, f: Path, files: dict):
    imps = []
    for line in f.read_text(encoding="utf-8").splitlines():
        s = line.strip()
        if not s or s == "module" or s.startswith("--"):
            continue
        m = re.match(r"^(?:public\s+)?import\s+(?:all\s+)?([\w.]+)", s)
        if m:
            dep = m.group(1)
            if dep in files and dep != mod:
                imps.append(dep)
        else:
            break
    return imps

def build_all():
    files = collect_modules()
    lean_paths = [str(LIB)] + [str(p) for p in sorted(PKGS.glob("*/.lake/build/lib/lean"))]
    env = os.environ.copy()
    env["TMPDIR"] = str(TMP)
    env["LEAN_PATH"] = ":".join(lean_paths)

    status = {}  # mod -> ("OK", dt) | ("FAIL", dt, output) | ("SKIP", failed_deps)
    order = []

    def visit(mod):
        if mod in status:
            return
        f = files[mod]
        deps = get_imports(mod, f, files)
        for d in deps:
            visit(d)
        bad_deps = [d for d in deps if status[d][0] != "OK"]
        if bad_deps:
            status[mod] = ("SKIP", bad_deps)
            order.append(mod)
            print(f"[SKIP] {mod} (blocked by {', '.join(bad_deps)})", flush=True)
            return
        out = (LIB / f.relative_to(SRC)).with_suffix(".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        t0 = time.time()
        print(f"[BUILD] {mod}", flush=True)
        res = subprocess.run(
            [
                str(LEAN_BIN), "--threads=2", "-R", ".",
                "-D", "autoImplicit=false",
                "-D", "relaxedAutoImplicit=false",
                "-D", "linter.unusedVariables=true",
                "-D", "warningAsError=true",
                "-o", str(out),
                str(f.relative_to(SRC)),
            ],
            cwd=str(SRC),
            env=env,
            capture_output=True,
            text=True,
        )
        dt = time.time() - t0
        order.append(mod)
        if res.returncode == 0:
            status[mod] = ("OK", dt)
            print(f"[OK] {mod} ({dt:.2f}s)", flush=True)
        else:
            combined = (res.stdout + "\n" + res.stderr).strip()
            status[mod] = ("FAIL", dt, combined)
            print(f"[FAIL] {mod} ({dt:.2f}s)", flush=True)
            print(combined, flush=True)

    for m in sorted(files):
        visit(m)

    ok_mods = [m for m in order if status[m][0] == "OK"]
    fail_mods = [m for m in order if status[m][0] == "FAIL"]
    skip_mods = [m for m in order if status[m][0] == "SKIP"]

    print("\n=== SUMMARY ===", flush=True)
    print(f"TOTAL={len(order)} OK={len(ok_mods)} FAIL={len(fail_mods)} SKIP={len(skip_mods)}", flush=True)
    if fail_mods:
        print("FAILED_MODULES:", ", ".join(fail_mods), flush=True)
    if skip_mods:
        print("SKIPPED_MODULES:", ", ".join(skip_mods), flush=True)

def main():
    setup_trial()
    build_all()

if __name__ == "__main__":
    main()
