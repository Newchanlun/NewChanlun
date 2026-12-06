module

import all Dual2493.PartADesign
import all Dual2493.PartB2InterfaceLaws
import all Dual2493.PartB2CanonicalTower
import all Dual2493.PartB2History
import all Dual2493.PartB1DivFrame
import all Dual2493.PartB3ShapeAndNucleation
import all Dual2493.PartDWitnesses
import all Dual2493.PartB1MarketWitness
import all Chan.Defs.Alt.Basic
import all Chan.Defs.Base.Segment
import all Chan.Defs.Level.Rule
import all Chan.Defs.Level.CarryNine
public meta import Lean

/-!
# 全量公理清单审计（含全部公开与 `_private` 定理）

使用 `import all` 加载全部 8 个新增研究模块与 4 个修改后的 `trial` 定义模块，
遍历每一个 `.thmInfo` 常量（显式区分公开与私有定理计数），
递归收集传递公理，核验并集为 `{propext, Quot.sound, Classical.choice}` 的子集。
-/

open Lean

run_elab do
  let env ← getEnv
  let researchMods : List Name := [
    `Dual2493.PartADesign,
    `Dual2493.PartB2InterfaceLaws,
    `Dual2493.PartB2CanonicalTower,
    `Dual2493.PartB2History,
    `Dual2493.PartB1DivFrame,
    `Dual2493.PartB3ShapeAndNucleation,
    `Dual2493.PartDWitnesses,
    `Dual2493.PartB1MarketWitness
  ]
  let trialMods : List Name := [
    `Chan.Defs.Alt.Basic,
    `Chan.Defs.Base.Segment,
    `Chan.Defs.Level.Rule,
    `Chan.Defs.Level.CarryNine
  ]
  let ms := researchMods ++ trialMods
  let allowed : List Name := [`propext, `Quot.sound, `Classical.choice]
  let mut totalCount : Nat := 0
  let mut pubCount : Nat := 0
  let mut privCount : Nat := 0
  let mut allAxs : List Name := []
  let mut entries : List (String × String × Bool × Array Name) := []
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
      let isPriv := isPrivateName n
      totalCount := totalCount + 1
      if isPriv then privCount := privCount + 1 else pubCount := pubCount + 1
      entries := entries ++ [(m.toString, n.toString, isPriv, axs)]
  let sorted := entries.toArray.qsort (fun a b =>
    if a.1 != b.1 then a.1 < b.1 else a.2.1 < b.2.1)
  for (m, n, isPriv, axs) in sorted do
    let tag := if isPriv then "PRIVATE" else "PUBLIC"
    logInfo m!"AXIOM_CHECK [{tag}] {m} {n} {axs}"
  logInfo m!"AXIOM_SUMMARY modules={ms.length} total_theorems={totalCount} public={pubCount} private={privCount} union_axioms={allAxs}"
