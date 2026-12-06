import ChanExplore.Step2477.Candidates
import ChanExplore.Step2477.StructureLaws
import ChanExplore.Step2477.Witnesses
import ChanExplore.Step2477.AuditAxioms
import ChanExplore.Step2477.CrossCheck
import Lean

/-!
# 票 #2477 第二步全量公理审计脚本

遍历环境中属于本项目全部核心定理模块（`Candidates`、`StructureLaws`、`Witnesses`）的
每一个声明（含全部公开与私有定理及内部引理）：
1. 核验不存在新增 `axiom`（`.axiomInfo`）或 `unsafe` 声明；
2. 对每一条 `.thmInfo`（含私有 `_private.*`）递归收集传递公理，核验并集仅含标准公理
   `propext`、`Quot.sound`、`Classical.choice`；
3. 按模块与名称排序输出完整清单与统计汇总。
-/

open Lean

run_elab do
  let env ← getEnv
  let ms : List Name := [
    `ChanExplore.Step2477.Candidates,
    `ChanExplore.Step2477.StructureLaws,
    `ChanExplore.Step2477.Witnesses,
    `ChanExplore.Step2477.AuditAxioms,
    `ChanExplore.Step2477.CrossCheck
  ]
  let allowed : List Name := [`propext, `Quot.sound, `Classical.choice]
  let mut count : Nat := 0
  let mut pubCount : Nat := 0
  let mut privCount : Nat := 0
  let mut allAxs : List Name := []
  let mut entries : List (String × String × String × Array Name) := []
  for (n, ci) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    let m := env.allImportedModuleNames[i.toNat]!
    unless ms.contains m do continue
    if ci matches .axiomInfo _ then
      throwError m!"检出非法自定义声明: 模块 {m} 常量 {n}"
    if ci.isUnsafe && !n.isInternal then
      throwError m!"检出非法不安全声明: 模块 {m} 常量 {n}"
    if ci matches .thmInfo _ then
      let axs ← collectAxioms n
      for ax in axs do
        unless allowed.contains ax do
          throwError m!"检出非标准公理: 模块 {m} 定理 {n} 依赖 {ax}"
        unless allAxs.contains ax do
          allAxs := allAxs ++ [ax]
      let vis := if isPrivateName n then "PRIV" else "PUB"
      if isPrivateName n then privCount := privCount + 1 else pubCount := pubCount + 1
      count := count + 1
      entries := entries ++ [(m.toString, vis, n.toString, axs)]
  let sorted := entries.toArray.qsort (fun a b =>
    if a.1 != b.1 then a.1 < b.1
    else if a.2.1 != b.2.1 then a.2.1 < b.2.1
    else a.2.2.1 < b.2.2.1)
  for (m, vis, n, axs) in sorted do
    logInfo m!"AXIOM_CHECK [{vis}] {m} {n} {axs}"
  logInfo m!"AXIOM_SUMMARY total_theorems={count} pub={pubCount} priv={privCount} union_axioms={allAxs}"
