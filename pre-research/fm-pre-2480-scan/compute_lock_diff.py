#!/usr/bin/env python3
"""
复用主干 verification/auditor/Auditor/EnvGates.lean 的 FM-lock-v3 规范序列化，
按 verification/runner/run.py:2463-2464 同款规则计算声明锁 sha256：
1. 在未改动主干基线上校验全部锁定模块与 statement-lock.json 零差异；
2. 在替换试验副本 build/replace_trial/ 上计算全部锁定模块的新锁哈希并输出精确差分；
3. 可选：同时计算「额外省去冗余 decide (k ≤ z.stop)」时的语句锁差分作为对照参考。
"""
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2480-scan")
PKGS = Path("/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages")
LEAN_BIN = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
LOGS = ROOT / "logs"

LOCKED_PREFIXES = ("Chan.Defs.", "Chan.Hypotheses.", "Chan.Audit.Literal.", "ChanChallenge.")

LOCK_RUNNER_LEAN = """\
import Lean
import Auditor.EnvGates

open Lean Meta

def main (args : List String) : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  let mods : Array Name := args.toArray.map String.toName
  let mut modSet : NameHashSet := {}
  for m in mods do
    modSet := modSet.insert m
  let env := (← Lean.importModules (mods.map fun m => { module := m }) {}
    (level := .private)).setExporting false
  let entries : Array FM.Entry := (env.constants.toList.filterMap fun (name, info) => do
    let idx ← env.getModuleIdxFor? name
    let mod ← env.header.moduleNames[idx.toNat]?
    if modSet.contains mod then some { mod, name, info } else none).toArray
  let options := maxRecDepth.set (maxHeartbeats.set {} 6000000) 1024
  let ctx : Core.Context := { fileName := "lock_runner", fileMap := default, options }
  let (code, _) ← (FM.run "6a" entries).run'.toIO ctx { env }
  return code
"""

def is_locked_mod(mod: str) -> bool:
    return any(mod.startswith(p) or mod == p[:-1] for p in LOCKED_PREFIXES)

def collect_locked_mods(src: Path):
    mods = []
    for folder in ("Chan", "ChanChallenge"):
        p = src / folder
        if p.exists():
            for f in p.rglob("*.lean"):
                mod = ".".join(f.relative_to(src).with_suffix("").parts)
                if is_locked_mod(mod):
                    mods.append(mod)
    return sorted(mods)

def ensure_auditor_lib(auditor_lib: Path):
    auditor_lib.mkdir(parents=True, exist_ok=True)
    out = auditor_lib / "Auditor" / "EnvGates.olean"
    out.parent.mkdir(parents=True, exist_ok=True)
    auditor_src = ROOT / "formal_math" / "verification" / "auditor"
    if not out.exists():
        env = os.environ.copy()
        env["TMPDIR"] = str(ROOT / "tmp_work")
        subprocess.run(
            [str(LEAN_BIN), "--threads=2", "-R", ".", "-o", str(out), "Auditor/EnvGates.lean"],
            cwd=str(auditor_src),
            env=env,
            check=True,
        )
        print("[OK] Built Auditor.EnvGates", flush=True)

def ensure_baseline_locked_built():
    locked = collect_locked_mods(ROOT / "formal_math")
    subprocess.run(
        ["python3", str(ROOT / "rebuild.py"), *locked],
        check=True,
    )
    return locked

def compute_locks(lib_dir: Path, auditor_lib: Path, mods: list[str], runner_path: Path):
    lean_paths = [str(lib_dir), str(auditor_lib)] + [
        str(p) for p in sorted(PKGS.glob("*/.lake/build/lib/lean"))
    ]
    env = os.environ.copy()
    env["TMPDIR"] = str(ROOT / "tmp_work")
    env["LEAN_PATH"] = ":".join(lean_paths)
    res = subprocess.run(
        [str(LEAN_BIN), "--run", str(runner_path), *mods],
        env=env,
        capture_output=True,
        text=True,
    )
    if res.returncode != 0:
        print("STDOUT:", res.stdout, file=sys.stderr)
        print("STDERR:", res.stderr, file=sys.stderr)
        raise SystemExit(f"lock_runner failed with exit code {res.returncode}")
    locks = {}
    findings = []
    for line in res.stdout.splitlines():
        if not line.strip():
            continue
        row = json.loads(line)
        if row[0] == "lock":
            _, name, mod, payload_obj = row
            payload = json.dumps(payload_obj, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
            locks[name] = (mod, hashlib.sha256(payload).hexdigest())
        elif row[0] == "finding":
            findings.append(row)
    return locks, findings

def diff_locks(expect: dict, actual: dict):
    removed = []
    unlisted = []
    changed = []
    for name in sorted(actual.keys() | expect.keys()):
        if name not in actual:
            removed.append((name, expect[name]))
        elif name not in expect:
            unlisted.append((name, actual[name][0], actual[name][1]))
        elif actual[name][1] != expect[name]:
            changed.append((name, actual[name][0], expect[name], actual[name][1]))
    return changed, removed, unlisted

def main():
    auditor_lib = ROOT / "build" / "auditor-lib"
    runner_path = ROOT / "build" / "lock_runner.lean"
    runner_path.parent.mkdir(parents=True, exist_ok=True)
    runner_path.write_text(LOCK_RUNNER_LEAN, encoding="utf-8")

    ensure_auditor_lib(auditor_lib)
    locked_mods = ensure_baseline_locked_built()
    expect = json.loads((ROOT / "formal_math" / "statement-lock.json").read_text(encoding="utf-8"))

    out_lines = []
    out_lines.append(f"LOCKED_MODULES_COUNT={len(locked_mods)}")
    out_lines.append(f"EXPECT_STATEMENT_LOCK_ENTRIES={len(expect)}")

    # 1. Verify baseline
    t0 = time.time()
    base_locks, base_findings = compute_locks(ROOT / "private-lib", auditor_lib, locked_mods, runner_path)
    b_ch, b_rm, b_un = diff_locks(expect, base_locks)
    out_lines.append(f"\n=== BASELINE VERIFICATION ({time.time() - t0:.2f}s) ===")
    out_lines.append(f"ACTUAL_ENTRIES={len(base_locks)} FINDINGS={len(base_findings)} CHANGED={len(b_ch)} REMOVED={len(b_rm)} UNLISTED={len(b_un)}")
    assert len(base_findings) == 0 and len(b_ch) == 0 and len(b_rm) == 0 and len(b_un) == 0, \
        f"Baseline mismatch! findings={base_findings} ch={b_ch[:5]} rm={b_rm[:5]} un={b_un[:5]}"

    # 2. Compute replacement trial diff
    trial_lib = ROOT / "build" / "replace_trial" / "private-lib"
    t1 = time.time()
    trial_locks, trial_findings = compute_locks(trial_lib, auditor_lib, locked_mods, runner_path)
    t_ch, t_rm, t_un = diff_locks(expect, trial_locks)
    out_lines.append(f"\n=== REPLACE TRIAL STATEMENT-LOCK DIFF ({time.time() - t1:.2f}s) ===")
    out_lines.append(f"ACTUAL_ENTRIES={len(trial_locks)} FINDINGS={len(trial_findings)} CHANGED={len(t_ch)} REMOVED={len(t_rm)} UNLISTED={len(t_un)}")
    for f in trial_findings:
        out_lines.append(f"  [FINDING] {f}")
    for name, mod, old_h, new_h in t_ch:
        out_lines.append(f"  [LOCK_CHANGED] {mod} :: {name}")
        out_lines.append(f"    old: {old_h}")
        out_lines.append(f"    new: {new_h}")
    for name, old_h in t_rm:
        out_lines.append(f"  [LOCK_REMOVED] {name}")
        out_lines.append(f"    old: {old_h}")
    for name, mod, new_h in t_un:
        out_lines.append(f"  [LOCK_UNLISTED] {mod} :: {name}")
        out_lines.append(f"    new: {new_h}")

    report_txt = "\n".join(out_lines) + "\n"
    (LOGS / "statement-lock-diff.log").write_text(report_txt, encoding="utf-8")
    print(report_txt, flush=True)

if __name__ == "__main__":
    main()
