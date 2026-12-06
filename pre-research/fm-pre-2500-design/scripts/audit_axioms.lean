module

import all Chan.Defs.Alt.Basic
import all Chan.Defs.Base.Segment
import all Chan.Defs.Center.Center
import all Chan.Defs.Level.Rule
import all Chan.Defs.Signal.Phase
import all Chan.Defs.Dynamics.Divergence
import all Chan.Proofs.InterfaceLaws
import all Chan.Proofs.Fm10bExpandBranch
import all Chan.Proofs.CanonicalTowerExistence
import all Chan.Proofs.CanonicalTowerHistory
import all Chan.Proofs.RealEndpoints
import all ChanTest.Fm10bChoiceCases
import all ChanTest.Fm10bParity
import all ChanTest.Fm10bPerfect
import all ChanTest.Fm2500RealEndpoints
public meta import Lean

/-!
# `#2500` 原型全量公理审计（覆盖全部新增与修改模块，含公开与私有定理）

使用 `import all` 加载全部 15 个涉及模块（5 个修改定义模块 + 1 个自动投影受锁模块
+ 5 个修改已有证明/测试模块 + 2 个传递恢复模块 + 2 个新增定理/见证模块），
遍历每个 `.thmInfo` 常量并收集全部传递公理，核验并集仅含标准公理
`{propext, Quot.sound, Classical.choice}`。
-/

open Lean

run_elab do
  let env ← getEnv
  let ms : List Name := [
    `Chan.Defs.Alt.Basic,
    `Chan.Defs.Base.Segment,
    `Chan.Defs.Center.Center,
    `Chan.Defs.Level.Rule,
    `Chan.Defs.Signal.Phase,
    `Chan.Defs.Dynamics.Divergence,
    `Chan.Proofs.InterfaceLaws,
    `Chan.Proofs.Fm10bExpandBranch,
    `Chan.Proofs.CanonicalTowerExistence,
    `Chan.Proofs.CanonicalTowerHistory,
    `Chan.Proofs.RealEndpoints,
    `ChanTest.Fm10bChoiceCases,
    `ChanTest.Fm10bParity,
    `ChanTest.Fm10bPerfect,
    `ChanTest.Fm2500RealEndpoints
  ]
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
