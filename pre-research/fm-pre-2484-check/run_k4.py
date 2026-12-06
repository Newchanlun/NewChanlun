#!/usr/bin/env python3
import hashlib, importlib.util, json, os, re, shutil, subprocess, sys
from pathlib import Path

CHK = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2484-check")
MAIN = Path("/Users/silencehan/Projects/NewChanlun")
BASE = "6b25a7e9c46ca791c81db1362922497113f2aaf3"
PKGS = Path("/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages")
LEAN = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
DRAFT_BUILD_DEPS = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2484-b17/scripts/build_deps.py")

BUILD = CHK / "build_k4"
FM_SRC = BUILD / "src/formal_math"
TMP = BUILD / "tmp"
BASE_OUT = BUILD / "base_out"
AUD_LIB = BUILD / "auditor_out"
if not (BASE_OUT / "Chan/Hypotheses/Dynamics.olean").exists() or not (AUD_LIB / "Main.olean").exists():
    if BUILD.exists():
        shutil.rmtree(BUILD)
    BUILD.mkdir(parents=True)
    (BUILD / "src").mkdir(parents=True)
    subprocess.run(
        f'git -C "{MAIN}" archive "{BASE}" formal_math | tar -xf - -C "{BUILD / "src"}"',
        shell=True, check=True
    )
    TMP.mkdir(parents=True)
    BASE_OUT.mkdir(parents=True)
    subprocess.run(
        [sys.executable, str(DRAFT_BUILD_DEPS), str(FM_SRC), str(BASE_OUT), str(TMP),
         "Chan.Hypotheses.Dynamics", "Chan.Defs.Dynamics.Divergence",
         "Chan.Defs.Level.SameLevel", "Chan.Defs.Level.NoCap"],
        check=True
    )
    (AUD_LIB / "Auditor").mkdir(parents=True)
    AUD_SRC = FM_SRC / "verification/auditor"
    PKG_PATHS = [str(p) for p in sorted(PKGS.glob("*/.lake/build/lib/lean"))]
    def _run_lean(args, lean_paths, cwd=BUILD):
        env = os.environ.copy()
        env["LEAN_PATH"] = ":".join(lean_paths + PKG_PATHS)
        env["TMPDIR"] = str(TMP)
        env["LEAN_NUM_THREADS"] = "2"
        cmd = [str(LEAN), "--threads=2", *args]
        res = subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True)
        if res.returncode != 0:
            raise RuntimeError(f"Lean failed ({res.returncode}): {cmd}\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}")
        return res.stdout, res.stderr
    for mod_rel in ["Auditor/EnvGates.lean", "Auditor/Headers.lean", "Auditor/Shape.lean", "Main.lean"]:
        olean = AUD_LIB / Path(mod_rel).with_suffix(".olean")
        _run_lean(["-DwarningAsError=true", "-R", str(AUD_SRC), "-o", str(olean), str(AUD_SRC / mod_rel)],
                  [str(AUD_LIB)], cwd=AUD_SRC)

AUD_SRC = FM_SRC / "verification/auditor"
PKG_PATHS = [str(p) for p in sorted(PKGS.glob("*/.lake/build/lib/lean"))]

def run_lean(args, lean_paths, cwd=BUILD):
    env = os.environ.copy()
    env["LEAN_PATH"] = ":".join(lean_paths + PKG_PATHS)
    env["TMPDIR"] = str(TMP)
    env["LEAN_NUM_THREADS"] = "2"
    cmd = [str(LEAN), "--threads=2", *args]
    res = subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(f"Lean failed ({res.returncode}): {cmd}\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}")
    return res.stdout, res.stderr

print("[K4] Baseline and Auditor ready.")

# 3. Lock dump helper using baseline Auditor.EnvGates
LOCK_DUMP = BUILD / "lock_dump.lean"
LOCK_DUMP.write_text("""
import Lean
import Auditor.EnvGates

open Lean Meta

def main (_args : List String) : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  let modNames := #[`Chan.Hypotheses.Dynamics]
  let modSet : NameHashSet := modNames.foldl (fun s m => s.insert m) {}
  let env := (← Lean.importModules (modNames.map fun m => { module := m }) {} (level := .private)).setExporting false
  let entries : Array FM.Entry := (env.constants.toList.filterMap fun (name, info) => do
    let idx ← env.getModuleIdxFor? name
    let mod ← env.header.moduleNames[idx.toNat]?
    if modSet.contains mod then some { mod, name, info } else none).toArray
  let mut failed := false
  for e in entries do
    if FM.locked e then
      match FM.statement env e with
      | .error detail =>
        IO.eprintln s!"ERR {e.name}: {detail}"
        failed := true
      | .ok j =>
        IO.println <| (Json.arr #[toJson "lock", toJson e.name.toString, toJson e.mod.toString, j]).compress
  return if failed then 1 else 0
""", encoding="utf-8")

def dump_locks(lib_dir: Path):
    out, _ = run_lean(["--run", str(LOCK_DUMP)], [str(AUD_LIB), str(lib_dir)])
    locks = {}
    for line in out.splitlines():
        if not line.strip():
            continue
        row = json.loads(line)
        assert row[0] == "lock"
        payload = json.dumps(row[3], ensure_ascii=False, separators=(",", ":")).encode("utf-8")
        locks[row[1]] = hashlib.sha256(payload).hexdigest()
    return locks

expect_all = json.loads((FM_SRC / "statement-lock.json").read_text(encoding="utf-8"))
expect_dyn = {k: v for k, v in expect_all.items() if k.startswith("Chan.Hypotheses.")}
base_dyn = dump_locks(BASE_OUT)
assert base_dyn == expect_dyn, f"Baseline lock mismatch: {set(base_dyn) ^ set(expect_dyn)}"
print(f"[K4] Baseline lock verified: total={len(expect_all)}, Chan.Hypotheses.*={len(base_dyn)}")

# 4. Patch Dynamics.lean and place DynamicsCrossing.lean + DynamicsCrossingWitnesses.lean in trial copy
MOD_FM = BUILD / "mod_fm"
for d in [MOD_FM, BUILD / "trial_out", BUILD / "alt_fm", BUILD / "alt_out"]:
    if d.exists():
        shutil.rmtree(d)
shutil.copytree(FM_SRC, MOD_FM)

orig_dyn = (MOD_FM / "Chan/Hypotheses/Dynamics.lean").read_text(encoding="utf-8")
old_block = """/-- B-17 的待检条件命题。在线判据在离开时刻读取同一前缀及其最后中枢；
按 #2322 U-3/U-7，只要求后续一次越过或触及离开侧核沿，不要求样本落入闭核。
[098:16] 「一个背驰后，无论是盘整背驰还是真正的背驰，理论只能保证其回拉原来的中枢，这是正确的思维方式，那么，回拉之后如何，这涉及预测。正确的思维是，把回拉后出现的情况进行完全的分类，根据每种分类对应的后果，决定你自己的对策。」 -/
def DivReturnsToCenterStmt (s : DynamicsInputs)
    (divNow : Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop) : Prop :=
  let h := prefixOf s.price (s.onset + 1)
  let d := (s.readStage s.depth h).val
  LivenessHyp s.rule s.readStage s.depth s.livenessBound s.price →
  InertiaHyp s.price s.accelerationCap →
  ExhaustionHyp s.residual s.side s.onset s.thrustBudget →
  PullbackHyp s.anchor s.restore s.minRestoringForce →
  divNow h d s.side →
    (∃ z, d.recent 0 d.steps.length = some z ∧ z.core = s.anchor) →
    ∃ t, s.onset < t ∧
      match s.side with
      | .up => s.price t ≤ s.anchor.hi
      | .down => s.anchor.lo ≤ s.price t"""

new_block = """/-- B-17 的显式经验假设。在离开时刻读取同一前缀及其最近中枢，当给定背驰判据与最近枢配准成立时，
后续存在严格更晚的时刻越过或触及离开侧核沿（按 #2322 U-3/U-7 口径，不要求样本落入闭核）。
[098:16] 「一个背驰后，无论是盘整背驰还是真正的背驰，理论只能保证其回拉原来的中枢，这是正确的思维方式，那么，回拉之后如何，这涉及预测。正确的思维是，把回拉后出现的情况进行完全的分类，根据每种分类对应的后果，决定你自己的对策。」 -/
def DivReturnsToCenterHyp (s : DynamicsInputs)
    (divNow : Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop) : Prop :=
  let h := prefixOf s.price (s.onset + 1)
  let d := (s.readStage s.depth h).val
  divNow h d s.side →
    (∃ z, d.recent 0 d.steps.length = some z ∧ z.core = s.anchor) →
    ∃ t, s.onset < t ∧
      match s.side with
      | .up => s.price t ≤ s.anchor.hi
      | .down => s.anchor.lo ≤ s.price t"""

assert old_block in orig_dyn, "old_block not found in Dynamics.lean"
(MOD_FM / "Chan/Hypotheses/Dynamics.lean").write_text(orig_dyn.replace(old_block, new_block, 1), encoding="utf-8")
shutil.copy2(CHK / "trial/DynamicsCrossing.lean", MOD_FM / "Chan/Proofs/DynamicsCrossing.lean")
shutil.copy2(CHK / "trial/DynamicsCrossingWitnesses.lean", MOD_FM / "ChanTest/DynamicsCrossingWitnesses.lean")

# 5. Compile modified Dynamics, new DynamicsCrossing, new DynamicsCrossingWitnesses with strict flags matching lakefile.toml
TRIAL_OUT = BUILD / "trial_out"
shutil.copytree(BASE_OUT, TRIAL_OUT)
(TRIAL_OUT / "Chan/Proofs").mkdir(parents=True, exist_ok=True)
(TRIAL_OUT / "ChanTest").mkdir(parents=True, exist_ok=True)

strict_flags = [
    "-DwarningAsError=true",
    "-DautoImplicit=false",
    "-DrelaxedAutoImplicit=false",
    "-Dlinter.unusedVariables=true",
]

for mod, rel in [
    ("Chan.Hypotheses.Dynamics", "Chan/Hypotheses/Dynamics.lean"),
    ("Chan.Proofs.DynamicsCrossing", "Chan/Proofs/DynamicsCrossing.lean"),
    ("ChanTest.DynamicsCrossingWitnesses", "ChanTest/DynamicsCrossingWitnesses.lean"),
]:
    olean = TRIAL_OUT / Path(rel).with_suffix(".olean")
    out, err = run_lean(strict_flags + ["-R", str(MOD_FM), "-o", str(olean), str(MOD_FM / rel)],
                        [str(TRIAL_OUT)], cwd=MOD_FM)
    assert not out.strip() and not err.strip(), f"Unexpected output compiling {mod}:\n{out}\n{err}"
    print(f"[K4] Compiled {mod} with zero warnings.")

# 6. Check lock diff (and verify binder name invariance q vs divNow)
new_dyn = dump_locks(TRIAL_OUT)
deleted = sorted(set(base_dyn) - set(new_dyn))
added = sorted(set(new_dyn) - set(base_dyn))
changed = sorted(k for k in (set(base_dyn) & set(new_dyn)) if base_dyn[k] != new_dyn[k])

# Also test with binder name `q` instead of `divNow`
alt_dyn_text = orig_dyn.replace(old_block, new_block.replace("divNow", "q"), 1)
ALT_FM = BUILD / "alt_fm"
shutil.copytree(MOD_FM, ALT_FM)
(ALT_FM / "Chan/Hypotheses/Dynamics.lean").write_text(alt_dyn_text, encoding="utf-8")
ALT_OUT = BUILD / "alt_out"
shutil.copytree(BASE_OUT, ALT_OUT)
run_lean(strict_flags + ["-R", str(ALT_FM), "-o", str(ALT_OUT / "Chan/Hypotheses/Dynamics.olean"),
                         str(ALT_FM / "Chan/Hypotheses/Dynamics.lean")], [str(ALT_OUT)], cwd=ALT_FM)
alt_dyn = dump_locks(ALT_OUT)
binder_invariant = (alt_dyn == new_dyn)

lock_report = {
    "baseline_total_keys": len(expect_all),
    "baseline_hypotheses_keys": len(base_dyn),
    "new_hypotheses_keys": len(new_dyn),
    "deleted": {k: base_dyn[k] for k in deleted},
    "changed": {k: {"before": base_dyn[k], "after": new_dyn[k]} for k in changed},
    "added": {k: new_dyn[k] for k in added},
    "binder_name_invariant_q_vs_divNow": binder_invariant,
}
(CHK / "logs/k4_lock_diff.json").write_text(json.dumps(lock_report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
print("[K4] Lock diff:", json.dumps(lock_report, indent=2, ensure_ascii=False))

# 7. Check axioms of all new theorems in DynamicsCrossing and DynamicsCrossingWitnesses
AXIOM_CHECK = BUILD / "check_k4_axioms.lean"
AXIOM_CHECK.write_text("""
import Lean
import Chan.Proofs.DynamicsCrossing
import ChanTest.DynamicsCrossingWitnesses

open Lean

#eval show MetaM Unit from do
  let env ← getEnv
  let whitelist : List Name := [`propext, `Classical.choice, `Quot.sound]
  let prefixes : List Name := [`Chan.Proofs.DynamicsCrossing, `ChanTest.DynamicsCrossingWitnesses]
  let mut thms : Array (Name × Array Name) := #[]
  let mut defs : Array (Name × String) := #[]
  for (n, info) in env.constants.map₁.toList do
    if prefixes.any (fun p => p.isPrefixOf n) then
      if !n.isInternal && !n.isInternalDetail then
        match info with
        | .thmInfo _ =>
          let axs ← Lean.collectAxioms n
          thms := thms.push (n, axs)
        | .defnInfo _ => defs := defs.push (n, "def")
        | .axiomInfo _ => defs := defs.push (n, "axiom")
        | _ => defs := defs.push (n, "other")
  let sortedThms := thms.qsort (fun a b => a.1.toString < b.1.toString)
  let sortedDefs := defs.qsort (fun a b => a.1.toString < b.1.toString)
  IO.println s!"TRIAL_THEOREM_COUNT={sortedThms.size}"
  for (n, axs) in sortedThms do
    let bad := axs.filter (fun a => !whitelist.contains a)
    IO.println s!"THM {n} AXIOMS={axs.toList} NON_WHITELIST={bad.toList}"
  IO.println s!"TRIAL_DEF_COUNT={sortedDefs.size}"
  for (n, k) in sortedDefs do
    IO.println s!"DEF {k} {n}"
""", encoding="utf-8")
ax_out, _ = run_lean([str(AXIOM_CHECK)], [str(TRIAL_OUT)])
(CHK / "logs/k4_axioms.log").write_text(ax_out, encoding="utf-8")
print(ax_out)

# 8. Run actual Auditor headers + shape-plan + shape on the 3 modified/new files!
# Collect all files in MOD_FM for shape-plan so package imports resolve cleanly
all_fm_files = []
for root_dir in ["Chan", "ChanTest", "ChanChallenge", "ChanDyn", "ChanExplore"]:
    base_d = MOD_FM / root_dir
    if base_d.is_dir():
        for p in sorted(base_d.rglob("*.lean")):
            rel = p.relative_to(MOD_FM).with_suffix("")
            mod = ".".join(rel.parts)
            all_fm_files.append([mod, str(p)])
for top_f in ["Chan.lean", "ChanExplore.lean"]:
    p = MOD_FM / top_f
    if p.exists():
        all_fm_files.append([p.stem, str(p)])

manifest_all = BUILD / "manifest_all.json"
manifest_all.write_text(json.dumps(all_fm_files, indent=2), encoding="utf-8")

aud_run = BUILD / "run_auditor_shape.lean"
aud_run.write_text("""
import Auditor.Headers
import Auditor.Shape

def main (args : List String) : IO UInt32 := do
  match args with
  | "headers" :: rest => FM.checkHeaders rest
  | "shape-plan" :: rest => FM.Shape.plan rest
  | "shape" :: rest => FM.Shape.run rest
  | _ => IO.eprintln "bad subcmd"; return 2
""", encoding="utf-8")

# Check headers on the 3 target files
target_3 = [
    ["Chan.Hypotheses.Dynamics", str(MOD_FM / "Chan/Hypotheses/Dynamics.lean")],
    ["Chan.Proofs.DynamicsCrossing", str(MOD_FM / "Chan/Proofs/DynamicsCrossing.lean")],
    ["ChanTest.DynamicsCrossingWitnesses", str(MOD_FM / "ChanTest/DynamicsCrossingWitnesses.lean")],
]
m3 = BUILD / "manifest_3.json"
m3.write_text(json.dumps(target_3, indent=2), encoding="utf-8")

# Check what entrypoint names Headers.lean and Shape.lean export first; handle via Main.lean directly!
print("[K4] Running Auditor Main.lean headers / shape-plan / shape ...")
hdr_out, hdr_err = run_lean(["--run", str(AUD_SRC / "Main.lean"), "headers", "--manifest", str(m3)],
                            [str(AUD_LIB)], cwd=MOD_FM)
print("HEADERS_OUT:", hdr_out.strip(), hdr_err.strip())

plan_out, plan_err = run_lean(["--run", str(AUD_SRC / "Main.lean"), "shape-plan", "--manifest", str(manifest_all)],
                              [str(AUD_LIB)], cwd=MOD_FM)
plan_rows = {}
for line in plan_out.splitlines():
    row = json.loads(line)
    if row[0] == "plan":
        plan_rows[row[2]] = row[3]
    elif row[0] == "finding":
        print("SHAPE_PLAN_FINDING:", row)

verified_mods = [m for m, _ in all_fm_files]
ver_file = BUILD / "verified_mods.json"
ver_file.write_text(json.dumps(verified_mods), encoding="utf-8")

shape_logs = []
for mod, path in target_3:
    libs = plan_rows[mod]
    group_m = BUILD / f"shape_{mod}.json"
    group_m.write_text(json.dumps({"libs": libs, "files": [[mod, path]]}), encoding="utf-8")
    sout, serr = run_lean(["--run", str(AUD_SRC / "Main.lean"), "shape",
                           "--verified", str(ver_file), "--manifest", str(group_m)],
                          [str(AUD_LIB)], cwd=MOD_FM)
    print(f"SHAPE[{mod}]:", sout.strip(), serr.strip())
    shape_logs.append((mod, sout.strip(), serr.strip()))
(CHK / "logs/k4_auditor_shape.log").write_text(
    "=== HEADERS ===\n" + hdr_out + hdr_err + "\n=== SHAPE ===\n" +
    "\n".join(f"{m}: {o} {e}" for m, o, e in shape_logs) + "\n", encoding="utf-8"
)

# 9. Run baseline precheck.py shape_entry and allowed rules on decl PR and proof PR file lists
spec = importlib.util.spec_from_file_location("precheck", str(FM_SRC / "verification/precheck/precheck.py"))
pc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pc)

decl_files = [
    b"formal_math/Chan/Hypotheses/Dynamics.lean",
    b"formal_math/statement-lock.json",
    b"formal_math/HISTORY.md",
    b"formal_math/formalization.yaml",
]
proof_files = [
    b"formal_math/Chan/Proofs/DynamicsCrossing.lean",
    b"formal_math/ChanTest/DynamicsCrossingWitnesses.lean",
]

precheck_lines = []
for role, flist in [(b"decl", decl_files), (b"proof", proof_files)]:
    rules = pc.ROLES[role]
    seen = {}
    issues = []
    def red(code, path, msg):
        issues.append((code, path.decode(), msg))
    for p in flist:
        ok = pc.allowed(p, (pc.FILE_MODE, b"0"*40), (pc.FILE_MODE, b"1"*40), rules)
        pc.shape_entry(p, pc.FILE_MODE, seen, red)
        is_trusted = pc.within(p, pc.TRUSTED_SURFACE)
        precheck_lines.append(f"role={role.decode()} path={p.decode()} allowed={ok} trusted_surface={is_trusted}")
        assert ok, f"NOT ALLOWED: {role} {p}"
        assert not is_trusted, f"TOUCHES TRUSTED SURFACE: {p}"
    assert not issues, f"SHAPE ISSUES for {role}: {issues}"
    precheck_lines.append(f"role={role.decode()} shape_entry_issues=0")

(CHK / "logs/k4_precheck.log").write_text("\n".join(precheck_lines) + "\n", encoding="utf-8")
print("[K4] Precheck rules:")
print("\n".join(precheck_lines))

# 10. Count definitions in DynamicsCrossingWitnesses.lean (top-level declarations)
wit_src = (CHK / "trial/DynamicsCrossingWitnesses.lean").read_text(encoding="utf-8")
decl_re = re.compile(r'^(?:private\s+)?(def|abbrev|theorem|structure|inductive)\s+([A-Za-z0-9_]+)', re.M)
decls = decl_re.findall(wit_src)
from collections import Counter
cnt = Counter(k for k, _ in decls)
print("[K4] ChanTest/DynamicsCrossingWitnesses.lean source decl counts:", dict(cnt))
for k, name in decls:
    print(f"  {k:8s} {name}")
