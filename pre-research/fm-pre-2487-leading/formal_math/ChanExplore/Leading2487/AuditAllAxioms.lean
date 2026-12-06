import ChanExplore.Leading2487.Defs
import ChanExplore.Leading2487.LawsCore
import ChanExplore.Leading2487.LawsAB
import ChanExplore.Leading2487.LawsC
import ChanExplore.Leading2487.Relations
import ChanExplore.Leading2487.UpperAndCleanSplit
import Lean

/-!
# 票 #2487 全量公理与声明卫生审计脚本

遍历本任务全部 6 个研究模块（`Defs`、`LawsCore`、`LawsAB`、`LawsC`、`Relations`、`UpperAndCleanSplit`）
中的所有常量（含全部 `private` 定理与自动生成引理），递归收集传递公理并核验：
1. 零新增 `axiom`、零 `unsafe`；
2. 所有定理与非 `unsafe` 定义的传递公理并集严格包含于 `{propext, Quot.sound, Classical.choice}`。
-/

open Lean

run_elab do
  let env ← getEnv
  let ms : List Name := [
    `ChanExplore.Leading2487.Defs,
    `ChanExplore.Leading2487.LawsCore,
    `ChanExplore.Leading2487.LawsAB,
    `ChanExplore.Leading2487.LawsC,
    `ChanExplore.Leading2487.Relations,
    `ChanExplore.Leading2487.UpperAndCleanSplit
  ]
  let allowed : List Name := [`propext, `Quot.sound, `Classical.choice]
  let mut thmCount : Nat := 0
  let mut defCount : Nat := 0
  let mut allAxs : List Name := []
  let mut entries : List (String × String × Array Name) := []
  for (n, ci) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    let m := env.allImportedModuleNames[i.toNat]!
    unless ms.contains m do continue
    if ci.isUnsafe && !n.toString.endsWith "._impl" then
      throwError m!"检出 unsafe 声明: 模块 {m} 声明 {n}"
    match ci with
    | .axiomInfo _ =>
      throwError m!"检出新增 axiom 声明: 模块 {m} 声明 {n}"
    | .thmInfo _ =>
      let axs ← collectAxioms n
      for ax in axs do
        unless allowed.contains ax do
          throwError m!"检出非标准公理: 模块 {m} 定理 {n} 依赖 {ax}"
        unless allAxs.contains ax do
          allAxs := allAxs ++ [ax]
      thmCount := thmCount + 1
      entries := entries ++ [(m.toString, n.toString, axs)]
    | .defnInfo _ =>
      if !ci.isUnsafe then
        let axs ← collectAxioms n
        for ax in axs do
          unless allowed.contains ax do
            throwError m!"检出定义依赖非标准公理: 模块 {m} 定义 {n} 依赖 {ax}"
        defCount := defCount + 1
    | _ => pure ()
  let sorted := entries.toArray.qsort (fun a b =>
    if a.1 != b.1 then a.1 < b.1 else a.2.1 < b.2.1)
  for (m, n, axs) in sorted do
    logInfo m!"AXIOM_CHECK {m} {n} {axs}"
  logInfo m!"AXIOM_SUMMARY total_theorems={thmCount} total_defs={defCount} union_axioms={allAxs}"
