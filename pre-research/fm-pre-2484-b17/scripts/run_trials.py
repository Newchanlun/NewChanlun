#!/usr/bin/env python3
"""Trial-compile Options A, B (B2 & B1), and C against baseline origin/main formal_math
and compute exact statement-lock diffs using Auditor.EnvGates."""
from pathlib import Path
import hashlib, json, os, shutil, subprocess, sys

REPO_FM = Path("/Volumes/AgentStorage/fm/tmp/work-2484-b17/repo/formal_math")
BASE_BUILD = Path("/Volumes/AgentStorage/fm/tmp/work-2484-b17/build-base")
TRIAL_ROOT = Path("/Volumes/AgentStorage/fm/tmp/work-2484-b17/trials")
PKGS = Path("/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages")
LEAN_BIN = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
TMP_DIR = Path("/Volumes/AgentStorage/fm/tmp/work-2484-b17/tmp")
LOGS_DIR = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2484-b17/logs")
RESEARCH_CROSSING = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2484-b17/lean/Chan/Proofs/DynamicsCrossing.lean")

TMP_DIR.mkdir(parents=True, exist_ok=True)
TRIAL_ROOT.mkdir(parents=True, exist_ok=True)
LOGS_DIR.mkdir(parents=True, exist_ok=True)

PKG_PATHS = [str(p) for p in sorted(PKGS.glob("*/.lake/build/lib/lean"))]

def run_lean(args, lean_paths, cwd):
    env = os.environ.copy()
    env["LEAN_PATH"] = ":".join(lean_paths + PKG_PATHS)
    env["TMPDIR"] = str(TMP_DIR)
    env["LEAN_NUM_THREADS"] = "2"
    cmd = [str(LEAN_BIN), "--threads=2", *args]
    res = subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(f"Command failed: {cmd}\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}")
    return res.stdout, res.stderr

# 1. Build Auditor.EnvGates once
AUDITOR_LIB = TRIAL_ROOT / "auditor-lib"
AUDITOR_LIB.mkdir(parents=True, exist_ok=True)
auditor_src = REPO_FM / "verification/auditor"
envgates_olean = AUDITOR_LIB / "Auditor/EnvGates.olean"
envgates_olean.parent.mkdir(parents=True, exist_ok=True)
if not envgates_olean.exists():
    print("[auditor] Building Auditor.EnvGates ...")
    run_lean(["-DwarningAsError=true", "-R", str(auditor_src), "-o", str(envgates_olean),
              str(auditor_src / "Auditor/EnvGates.lean")], [str(AUDITOR_LIB)], auditor_src)

LOCK_DUMP_SCRIPT = TRIAL_ROOT / "lock_dump_dyn.lean"
LOCK_DUMP_SCRIPT.write_text("""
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

def dump_dyn_locks(lib_dir: Path):
    stdout, _ = run_lean(["--run", str(LOCK_DUMP_SCRIPT)], [str(AUDITOR_LIB), str(lib_dir)], TRIAL_ROOT)
    locks = {}
    for line in stdout.splitlines():
        if not line.strip():
            continue
        row = json.loads(line)
        assert row[0] == "lock"
        name, mod, payload_obj = row[1], row[2], row[3]
        payload = json.dumps(payload_obj, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
        locks[name] = hashlib.sha256(payload).hexdigest()
    return locks

# Verify baseline Dynamics lock keys match statement-lock.json exactly
expect_all = json.loads((REPO_FM / "statement-lock.json").read_text(encoding="utf-8"))
expect_dyn = {k: v for k, v in expect_all.items() if k.startswith("Chan.Hypotheses.")}
base_dyn = dump_dyn_locks(BASE_BUILD)
assert base_dyn == expect_dyn, f"Baseline lock mismatch! diff keys: {set(base_dyn)^set(expect_dyn)}"
print(f"[baseline] Verified {len(base_dyn)} Chan.Hypotheses.* lock keys match statement-lock.json 100%.")

orig_dyn_text = (REPO_FM / "Chan/Hypotheses/Dynamics.lean").read_text(encoding="utf-8")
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
assert old_block in orig_dyn_text

crossing_base = RESEARCH_CROSSING.read_text(encoding="utf-8")
# Strip the last theorem divReturnsToCenter_of_exhaustion_pullback for variants that remove DivReturnsToCenterStmt
marker = "/-- 主干现行 `DivReturnsToCenterStmt` 的直接证明"
crossing_core = crossing_base[:crossing_base.index(marker)] + "end Chan.Proofs.DynamicsCrossing\n"

variants = {}

# Variant A (delete DivReturnsToCenterStmt, prove crossing in Chan/Proofs/DynamicsCrossing.lean)
variants["option_A_delete"] = (
    orig_dyn_text.replace(old_block + "\n\n", ""),
    crossing_core,
)

# Variant A2 (rewrite DivReturnsToCenterStmt in place to 2-premise stmt)
a2_block = """/-- B-17 越沿命题（两项前件版）：仅由推力衰竭与一致正回复推出后续存在时刻越过或触及离开侧核沿。
[033:26] 「对a+A+b+B+c，背驰的大概意思就是c段的力度比b的小了。」 -/
def DivReturnsToCenterStmt (s : DynamicsInputs) : Prop :=
  ExhaustionHyp s.residual s.side s.onset s.thrustBudget →
  PullbackHyp s.anchor s.restore s.minRestoringForce →
    ∃ t, s.onset < t ∧
      match s.side with
      | .up => s.price t ≤ s.anchor.hi
      | .down => s.anchor.lo ≤ s.price t"""
variants["option_A_inplace"] = (
    orig_dyn_text.replace(old_block, a2_block),
    crossing_core.replace("end Chan.Proofs.DynamicsCrossing\n", """theorem divReturnsToCenter_of_exhaustion_pullback (s : DynamicsInputs) :
    DivReturnsToCenterStmt s :=
  crossing_of_exhaustion_pullback s

end Chan.Proofs.DynamicsCrossing
"""),
)

# Variant B-B2 (delete DivReturnsToCenterStmt, add DivImpliesFiniteExhaustionHyp, prove crossing + composition)
b2_block = """/-- B-17 显式背驰桥接假设（存在有限预算版）：当下背驰且最近枢配准到 `s.anchor` 时，
存在某个非负有限预算使残余推力衰竭成立。原文仅有定性比喻与局部比较说理，属独立经验假设。
[033:26] 「所谓顶背驰，就是最后这个中枢，向上离开比向下离开要弱，而中枢有这样的特性，就是对无论向上或向下离开的，都有相同的回拉作用，既然向上离开比向下离开要弱，而向下离开都能拉回中枢，那向上的离开当然也能拉回中枢里，对于b+B+c向上的走势，这就构成顶背驰，而对于b+B+c向下的走势，就构成底背驰。」
[098:16] 「一个背驰后，无论是盘整背驰还是真正的背驰，理论只能保证其回拉原来的中枢，这是正确的思维方式，那么，回拉之后如何，这涉及预测。正确的思维是，把回拉后出现的情况进行完全的分类，根据每种分类对应的后果，决定你自己的对策。」 -/
def DivImpliesFiniteExhaustionHyp (s : DynamicsInputs)
    (divNow : Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop) : Prop :=
  let h := prefixOf s.price (s.onset + 1)
  let d := (s.readStage s.depth h).val
  divNow h d s.side →
    (∃ z, d.recent 0 d.steps.length = some z ∧ z.core = s.anchor) →
    ∃ budget : Rat, ExhaustionHyp s.residual s.side s.onset budget"""
b2_extra = """theorem crossing_of_div_bridge (s : DynamicsInputs)
    (divNow : Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop) :
    let h := prefixOf s.price (s.onset + 1)
    let d := (s.readStage s.depth h).val
    DivImpliesFiniteExhaustionHyp s divNow →
    PullbackHyp s.anchor s.restore s.minRestoringForce →
    divNow h d s.side →
    (∃ z, d.recent 0 d.steps.length = some z ∧ z.core = s.anchor) →
    ∃ t, s.onset < t ∧
      match s.side with
      | .up => s.price t ≤ s.anchor.hi
      | .down => s.anchor.lo ≤ s.price t := by
  dsimp only
  intro hbridge hp hdiv hreg
  obtain ⟨budget, he⟩ := hbridge hdiv hreg
  exact crossing_of_exhaustion_pullback_budget s budget he hp

end Chan.Proofs.DynamicsCrossing
"""
variants["option_B_B2"] = (
    orig_dyn_text.replace(old_block, b2_block),
    crossing_core.replace("end Chan.Proofs.DynamicsCrossing\n", b2_extra),
)

# Variant B-B1 (delete DivReturnsToCenterStmt, add DivImpliesExhaustionHyp)
b1_block = """/-- B-17 显式背驰桥接假设（固定预算版）：当下背驰且最近枢配准到 `s.anchor` 时，
残余推力在给定预算 `s.thrustBudget` 下衰竭成立。原文仅有定性比喻与局部比较说理，属独立经验假设。
[033:26] 「所谓顶背驰，就是最后这个中枢，向上离开比向下离开要弱，而中枢有这样的特性，就是对无论向上或向下离开的，都有相同的回拉作用，既然向上离开比向下离开要弱，而向下离开都能拉回中枢，那向上的离开当然也能拉回中枢里，对于b+B+c向上的走势，这就构成顶背驰，而对于b+B+c向下的走势，就构成底背驰。」
[098:16] 「一个背驰后，无论是盘整背驰还是真正的背驰，理论只能保证其回拉原来的中枢，这是正确的思维方式，那么，回拉之后如何，这涉及预测。正确的思维是，把回拉后出现的情况进行完全的分类，根据每种分类对应的后果，决定你自己的对策。」 -/
def DivImpliesExhaustionHyp (s : DynamicsInputs)
    (divNow : Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop) : Prop :=
  let h := prefixOf s.price (s.onset + 1)
  let d := (s.readStage s.depth h).val
  divNow h d s.side →
    (∃ z, d.recent 0 d.steps.length = some z ∧ z.core = s.anchor) →
    ExhaustionHyp s.residual s.side s.onset s.thrustBudget"""
b1_extra = """theorem crossing_of_div_bridge (s : DynamicsInputs)
    (divNow : Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop) :
    let h := prefixOf s.price (s.onset + 1)
    let d := (s.readStage s.depth h).val
    DivImpliesExhaustionHyp s divNow →
    PullbackHyp s.anchor s.restore s.minRestoringForce →
    divNow h d s.side →
    (∃ z, d.recent 0 d.steps.length = some z ∧ z.core = s.anchor) →
    ∃ t, s.onset < t ∧
      match s.side with
      | .up => s.price t ≤ s.anchor.hi
      | .down => s.anchor.lo ≤ s.price t := by
  dsimp only
  intro hbridge hp hdiv hreg
  exact crossing_of_exhaustion_pullback s (hbridge hdiv hreg) hp

end Chan.Proofs.DynamicsCrossing
"""
variants["option_B_B1"] = (
    orig_dyn_text.replace(old_block, b1_block),
    crossing_core.replace("end Chan.Proofs.DynamicsCrossing\n", b1_extra),
)

# Variant B-B3 (delete DivReturnsToCenterStmt, add DivImpliesExhaustionUnderDynHyp)
b3_block = """/-- B-17 显式背驰桥接假设（条件桥接版）：在活性、惯性与一致正回复同时成立下，
当下背驰且最近枢配准到 `s.anchor` 时，存在某个非负有限预算使残余推力衰竭成立。
[033:26] 「所谓顶背驰，就是最后这个中枢，向上离开比向下离开要弱，而中枢有这样的特性，就是对无论向上或向下离开的，都有相同的回拉作用，既然向上离开比向下离开要弱，而向下离开都能拉回中枢，那向上的离开当然也能拉回中枢里，对于b+B+c向上的走势，这就构成顶背驰，而对于b+B+c向下的走势，就构成底背驰。」
[098:16] 「一个背驰后，无论是盘整背驰还是真正的背驰，理论只能保证其回拉原来的中枢，这是正确的思维方式，那么，回拉之后如何，这涉及预测。正确的思维是，把回拉后出现的情况进行完全的分类，根据每种分类对应的后果，决定你自己的对策。」 -/
def DivImpliesExhaustionUnderDynHyp (s : DynamicsInputs)
    (divNow : Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop) : Prop :=
  let h := prefixOf s.price (s.onset + 1)
  let d := (s.readStage s.depth h).val
  LivenessHyp s.rule s.readStage s.depth s.livenessBound s.price →
  InertiaHyp s.price s.accelerationCap →
  PullbackHyp s.anchor s.restore s.minRestoringForce →
  divNow h d s.side →
    (∃ z, d.recent 0 d.steps.length = some z ∧ z.core = s.anchor) →
    ∃ budget : Rat, ExhaustionHyp s.residual s.side s.onset budget"""
b3_extra = """theorem crossing_of_div_bridge (s : DynamicsInputs)
    (divNow : Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop) :
    let h := prefixOf s.price (s.onset + 1)
    let d := (s.readStage s.depth h).val
    DivImpliesExhaustionUnderDynHyp s divNow →
    LivenessHyp s.rule s.readStage s.depth s.livenessBound s.price →
    InertiaHyp s.price s.accelerationCap →
    PullbackHyp s.anchor s.restore s.minRestoringForce →
    divNow h d s.side →
    (∃ z, d.recent 0 d.steps.length = some z ∧ z.core = s.anchor) →
    ∃ t, s.onset < t ∧
      match s.side with
      | .up => s.price t ≤ s.anchor.hi
      | .down => s.anchor.lo ≤ s.price t := by
  dsimp only
  intro hbridge hl hi hp hdiv hreg
  obtain ⟨budget, he⟩ := hbridge hl hi hp hdiv hreg
  exact crossing_of_exhaustion_pullback_budget s budget he hp

end Chan.Proofs.DynamicsCrossing
"""
variants["option_B_B3"] = (
    orig_dyn_text.replace(old_block, b3_block),
    crossing_core.replace("end Chan.Proofs.DynamicsCrossing\n", b3_extra),
)

# Variant C (keep Dynamics.lean unchanged, prove crossing + original DivReturnsToCenterStmt in Chan/Proofs/)
variants["option_C_keep"] = (
    orig_dyn_text,
    crossing_base,
)

report = {}
for name, (dyn_text, proof_text) in variants.items():
    print(f"=== Trial {name} ===")
    vdir = TRIAL_ROOT / name
    if vdir.exists():
        shutil.rmtree(vdir)
    src = vdir / "src"
    lib = vdir / "lib"
    shutil.copytree(BASE_BUILD, lib)
    (src / "Chan/Hypotheses").mkdir(parents=True, exist_ok=True)
    (src / "Chan/Proofs").mkdir(parents=True, exist_ok=True)
    (lib / "Chan/Proofs").mkdir(parents=True, exist_ok=True)

    dyn_file = src / "Chan/Hypotheses/Dynamics.lean"
    proof_file = src / "Chan/Proofs/DynamicsCrossing.lean"
    dyn_file.write_text(dyn_text, encoding="utf-8")
    proof_file.write_text(proof_text, encoding="utf-8")

    # Compile Dynamics.lean with -DwarningAsError=true -DautoImplicit=false
    run_lean(["-DwarningAsError=true", "-DautoImplicit=false", "-R", str(src),
              "-o", str(lib / "Chan/Hypotheses/Dynamics.olean"), str(dyn_file)],
             [str(lib)], src)
    # Compile DynamicsCrossing.lean
    run_lean(["-DwarningAsError=true", "-DautoImplicit=false", "-R", str(src),
              "-o", str(lib / "Chan/Proofs/DynamicsCrossing.olean"), str(proof_file)],
             [str(lib)], src)

    new_locks = dump_dyn_locks(lib)
    removed = sorted(set(base_dyn) - set(new_locks))
    added = sorted(set(new_locks) - set(base_dyn))
    changed = sorted(k for k in (set(base_dyn) & set(new_locks)) if base_dyn[k] != new_locks[k])
    report[name] = {
        "compile_ok": True,
        "removed": {k: base_dyn[k] for k in removed},
        "added": {k: new_locks[k] for k in added},
        "changed": {k: {"old": base_dyn[k], "new": new_locks[k]} for k in changed},
    }
    print(f"  OK | removed={removed} added={added} changed={changed}")

out_json = LOGS_DIR / "trial-locks.json"
out_json.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
print(f"Wrote {out_json}")
