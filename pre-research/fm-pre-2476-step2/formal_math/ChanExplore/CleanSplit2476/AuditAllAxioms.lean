import ChanExplore.CleanSplit2476.Defs
import ChanExplore.CleanSplit2476.Laws
import ChanExplore.CleanSplit2476.Relations
import ChanExplore.CleanSplit2476.Witnesses
import ChanExplore.CleanSplit2476.CrossCheck
import Lean

/-!
# 全量公理清单审计脚本（票 #2476 第二步）

遍历环境中属于本任务全部 5 个新增模块
（`Defs`、`Laws`、`Relations`、`Witnesses`、`CrossCheck`）
中所有定理与定义（含全部 `private` 定理与自动生成引理），递归收集其传递公理：
1. 核验不存在任何模块内新增的 `axiom`（`.axiomInfo`）或 `unsafe` 声明；
2. 核验全部 `.thmInfo` 声明的传递公理并集仅包含 Lean 标准三公理
   （`propext`、`Quot.sound`、`Classical.choice`）；
3. 如检出任何非标准公理（含 `sorryAx`、`Lean.ofReduceBool`、`Lean.trustCompiler` 等），
   立即报错退出。
-/

open Lean

run_elab do
  let env ← getEnv
  let ms : List Name := [
    `ChanExplore.CleanSplit2476.Defs,
    `ChanExplore.CleanSplit2476.Laws,
    `ChanExplore.CleanSplit2476.Relations,
    `ChanExplore.CleanSplit2476.Witnesses,
    `ChanExplore.CleanSplit2476.CrossCheck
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
