import R5_StepWitnesses
import StateCriterion
import Lean.Util.FoldConsts
import Lean.Elab.Command
open Lean Elab Command
namespace AuditDecls
def mods : List Name := [`PenCommon, `R5_Budget, `INV_P123, `INV1_Decomp, `StateCriterion, `INV2_Dual, `TU12_R10_Uniqueness, `R5_StepWitnesses]
def modOf (env : Environment) (n : Name) : Name := Id.run do
  let some i := env.getModuleIdxFor? n | return .anonymous
  return env.header.moduleNames[i]!
def report (n : Name) : CommandElabM Unit := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := [n]
  let mut budget : NameSet := {}
  while let x :: rest := todo do
    todo := rest
    if seen.contains x then continue
    seen := seen.insert x
    let m := modOf env x
    if !mods.contains m then continue
    if m == `R5_Budget then budget := budget.insert x
    let some c := env.find? x | throwError "找不到 {x}"
    for y in c.getUsedConstantsAsSet do
      if mods.contains (modOf env y) then todo := y :: todo
  let some c := env.find? n | throwError "找不到 {n}"
  let base := c.type.getUsedConstants.toList.filter (fun k => `Chan.Defs.Base |>.isPrefixOf k)
  logInfo m!"定理 {n}，类型中的主干常量 {base}，传递依赖预算文件 {budget.toList}"
run_cmd do
  let targets : List Name := [`Fm2560.r5_penPivots_budget_sufficient, `Fm2560.r5_saturatePivots_reaches_fixpoint, `Fm2560.penPivots_choicesSaturated, `Fm2560.inv1_sublist, `Fm2560.inv1_isChain_validPenPair, `Fm2560.inv1_nonempty_of_scan_nonempty, `Fm2560.inv1_chainUndominated, `Fm2560.inv1_choicesSaturated, `Fm2560.inv1_validPenDecomp, `Fm2560.inv1_validPenDecompOld, `Fm2560.inv1_parsePens_length_eq, `Fm2560.inv2_penPivots_dual, `Fm2560.inv2_parsePens_dual, `Fm2560.inv2_penOnlineState_dual, `Fm2560.validPenDecompOld_dual, `Fm2560.inv2_validPenDecomp_dual, `Fm2560.klineNormalize_dual, `Fm2560.inv2_parsePens_klineNormalize_dual, `Fm2560.inv_p1_stack_bottom_kind, `Fm2560.inv_p2_stack_bottom_monotone_replace, `Fm2560.inv_p3_penPivots_has_global_best, `Fm2560.inv_p3_penPivots_has_global_extreme, `Fm2560.tu12_r10_unique_decomp_any_rule, `Fm2560.item5_tu12_unique_decomp, `Fm2560.item6_r10_unique_decomp_disjoint, `Fm2560.penPivots_eq_nil_iff_scanLocalFractals_eq_nil, `Fm2560.penOnlineState_eq_none_iff_penPivots_eq_nil, `Fm2560.item7_penOnlineState_none_equiv, `Fm2560Witness.witness_saw7_steps, `Fm2560Witness.witness_saw13_steps, `Fm2560Witness.witness_climb14_steps, `Fm2560Witness.witness_climb24_steps]
  for n in targets do report n
end AuditDecls
