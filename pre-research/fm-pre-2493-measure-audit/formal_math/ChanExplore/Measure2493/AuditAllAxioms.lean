import ChanExplore.Measure2493.BaseDefs
import ChanExplore.Measure2493.PartAConsumers
import ChanExplore.Measure2493.NoCapUpperTheorems
import ChanExplore.Measure2493.NoCapUpperCandidates
import ChanExplore.Measure2493.PartBGates
import ChanExplore.Measure2493.PartBUpperShape
import ChanExplore.Measure2493.CrossCheck
import Lean

/-!
# 全量公理清单审计脚本

遍历环境中属于本项目全部 7 个新增模块（含所有私有与自动生成定理/引理）的每一个 `.thmInfo` 声明，
递归收集其传递公理，核验并集仅包含 Lean 标准三公理（`propext`、`Quot.sound`、`Classical.choice`）。
如检出任何非标准公理（含 `sorryAx`、`Lean.ofReduceBool`、`Lean.trustCompiler` 等），立即报错退出。
-/

open Lean

run_elab do
  let env ← getEnv
  let ms : List Name := [
    `ChanExplore.Measure2493.BaseDefs,
    `ChanExplore.Measure2493.PartAConsumers,
    `ChanExplore.Measure2493.NoCapUpperTheorems,
    `ChanExplore.Measure2493.NoCapUpperCandidates,
    `ChanExplore.Measure2493.PartBGates,
    `ChanExplore.Measure2493.PartBUpperShape,
    `ChanExplore.Measure2493.CrossCheck
  ]
  let allowed : List Name := [`propext, `Quot.sound, `Classical.choice]
  let mut count : Nat := 0
  let mut allAxs : List Name := []
  let mut entries : List (String × String × Array Name) := []
  for (n, ci) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    let m := env.allImportedModuleNames[i.toNat]!
    unless ms.contains m do continue
    if ci matches .thmInfo _ then
      let axs ← collectAxioms n
      for ax in axs do
        unless allowed.contains ax do
          throwError m!"检出非标准公理: 模块 {m} 定理 {n} 依赖 {ax}"
        unless allAxs.contains ax do
          allAxs := allAxs ++ [ax]
      count := count + 1
      entries := entries ++ [(m.toString, n.toString, axs)]
  let sorted := entries.toArray.qsort (fun a b =>
    if a.1 != b.1 then a.1 < b.1 else a.2.1 < b.2.1)
  for (m, n, axs) in sorted do
    logInfo m!"AXIOM_CHECK {m} {n} {axs}"
  logInfo m!"AXIOM_SUMMARY total_theorems={count} union_axioms={allAxs}"
