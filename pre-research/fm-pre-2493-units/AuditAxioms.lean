import Lean
import ChanExplore.Units2493.Interface
import ChanExplore.Units2493.Design1
import ChanExplore.Units2493.Design2
import ChanExplore.Units2493.ShapeAndRelation
import ChanExplore.Units2493.WitnessEval

open Lean

/-!
全量公理审计脚本（覆盖 `ChanExplore.Units2493.*` 全部公开与 `private` 定理及定义）。
允许的标准公理集合仅为 `{propext, Classical.choice, Quot.sound}`；
若出现 `sorryAx`、`Lean.ofReduceBool`、`Lean.trustCompiler` 或任何自定义公理则报错退出。
-/

def isAllowedAxiom (n : Name) : Bool :=
  n == ``propext || n == ``Classical.choice || n == ``Quot.sound

def isTargetConst (n : Name) : Bool :=
  let s := n.toString
  ((s.splitOn "ChanExplore.Units2493").length > 1) &&
    !(s.endsWith "._cstage1") && !(s.endsWith "._cstage2") &&
    !(s.endsWith ".match_1") && !(s.endsWith ".match_2") &&
    !(s.endsWith ".match_3") && !(s.endsWith ".match_4") &&
    !(s.endsWith "._sunfold") && !(s.endsWith ".eq_1") &&
    !(s.endsWith ".eq_2") && !(s.endsWith ".eq_3") &&
    !(s.endsWith ".eq_def") && !(s.endsWith "._eq_1")

#eval show MetaM Unit from do
  let env ← getEnv
  let mut theoremNames : Array Name := #[]
  let mut privateTheorems : Nat := 0
  let mut publicTheorems : Nat := 0
  let mut defNames : Array Name := #[]
  for (n, info) in env.constants.toList do
    if isTargetConst n then
      match info with
      | .thmInfo _ =>
        theoremNames := theoremNames.push n
        if n.toString.startsWith "_private." then
          privateTheorems := privateTheorems + 1
        else
          publicTheorems := publicTheorems + 1
      | .defnInfo _ =>
        defNames := defNames.push n
      | .axiomInfo _ =>
        throwError "FORBIDDEN AXIOM DECLARED IN TARGET MODULES: {n}"
      | _ => pure ()
  let sortedThms := theoremNames.qsort (fun a b => a.toString < b.toString)
  let sortedDefs := defNames.qsort (fun a b => a.toString < b.toString)
  IO.println s!"[AUDIT] target_theorems={sortedThms.size} (public={publicTheorems}, private={privateTheorems}), target_defs={sortedDefs.size}"
  let mut badCount : Nat := 0
  let mut seenAxioms : Array Name := #[]
  for n in sortedThms do
    let axs ← Lean.collectAxioms n
    let axSorted := axs.qsort (fun a b => a.toString < b.toString)
    for a in axSorted do
      if !seenAxioms.contains a then
        seenAxioms := seenAxioms.push a
      if !isAllowedAxiom a then
        badCount := badCount + 1
        IO.println s!"[FORBIDDEN] theorem {n} uses disallowed axiom {a}"
    let axStr := if axSorted.isEmpty then "(none)" else ", ".intercalate (axSorted.toList.map Name.toString)
    IO.println s!"[THM] {n} : [{axStr}]"
  for n in sortedDefs do
    let axs ← Lean.collectAxioms n
    for a in axs do
      if !seenAxioms.contains a then
        seenAxioms := seenAxioms.push a
      if !isAllowedAxiom a then
        badCount := badCount + 1
        IO.println s!"[FORBIDDEN] def {n} uses disallowed axiom {a}"
  let seenStr := ", ".intercalate ((seenAxioms.qsort (fun a b => a.toString < b.toString)).toList.map Name.toString)
  IO.println s!"[SUMMARY] audited_theorems={sortedThms.size} (public={publicTheorems}, private={privateTheorems}), audited_defs={sortedDefs.size}, distinct_axioms=[{seenStr}], forbidden={badCount}"
  if badCount > 0 then
    throwError "Axiom audit failed with {badCount} forbidden axiom usages"
