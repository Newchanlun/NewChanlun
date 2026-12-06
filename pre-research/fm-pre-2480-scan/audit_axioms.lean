import all ChanExplore.ScanTight2480
import Lean

/-!
票 #2480 全量公理审计脚本：
遍历 `ChanExplore.ScanTight2480` 中全部常量（含公开与私有定理），核验不存在新增
`axiom`、不安全声明、部分定义、外部实现或禁用公理，并输出逐条公理清单。
-/

open Lean

run_elab do
  let env ← getEnv
  let ms : List Name := [`ChanExplore.ScanTight2480]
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
      throwError m!"检出非法自定义公理: 模块 {m} 常量 {n}"
    if ci.isUnsafe && !n.isInternal then
      throwError m!"检出非法不安全声明: 模块 {m} 常量 {n}"
    if ci.isPartial && !n.isInternal then
      throwError m!"检出非法部分定义: 模块 {m} 常量 {n}"
    if isExtern env n then
      throwError m!"检出非法 extern 声明: 模块 {m} 常量 {n}"
    if (Compiler.getImplementedBy? env n).isSome then
      throwError m!"检出非法 implemented_by 声明: 模块 {m} 常量 {n}"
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
