import Lean

open Lean

private def origin (env : Environment) (n : Name) : Name :=
  (env.getModuleIdxFor? n).map (fun i => env.allImportedModuleNames[i.toNat]!) |>.getD .anonymous

private def deps (ci : ConstantInfo) : Array Name := Id.run do
  let mut result := #[]
  for d in ci.getUsedConstantsAsSet do
    result := result.push d
  return result

-- 以两个目标为起点沿引用反向取传递闭包；不把 import 本身当作声明依赖。
private def census (env : Environment) (modules : Array Name) (seed : Name) : IO Unit := do
  unless (env.find? seed).isSome do
    throw (IO.userError s!"找不到目标 {seed}")
  let decls := env.constants.fold (init := #[]) fun decls n ci =>
    let m := origin env n
    if modules.contains m then decls.push (m,n,deps ci) else decls
  IO.println s!"目标：{seed}（扫描 {modules.size} 个模块、{decls.size} 个常量）"
  let mut hits : NameSet := {seed}
  for _ in [:decls.size+1] do
    let mut changed := false
    for (_,n,ds) in decls do
      if !hits.contains n && ds.any hits.contains then
        hits := hits.insert n
        changed := true
    unless changed do break
  let mut lines := #[]
  for (m,n,ds) in decls do
    if n != seed && hits.contains n then
      let via := ds.filter (fun d => d != n && hits.contains d)
      let kind := if via.contains seed then "直接" else "间接"
      lines := lines.push s!"{m}\t{n}\t{kind}\t{String.intercalate ", " (via.toList.map toString)}"
  for line in lines.qsort (· < ·) do IO.println line
  IO.println s!"引用者共 {lines.size} 个（不计目标自身）"

-- 与逐条 #print axioms 互补：遍历新定理内核类型和证明项的所有传递依赖。
private def checkProofs (env : Environment) (mod : Name) : IO Unit := do
  let roots := env.constants.fold (init := #[]) fun acc n ci =>
    if origin env n == mod then
      match ci with
      | .thmInfo _ => acc.push n
      | _ => acc
    else acc
  if roots.isEmpty then throw (IO.userError "未载入新证明")
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  while let some n := pending.back? do
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw (IO.userError s!"无法读取 {n}")
    if ci.isPartial || ci.isUnsafe then
      throw (IO.userError s!"发现 partial / unsafe 依赖 {n}")
    if let .axiomInfo _ := ci then
      unless #["propext", "Classical.choice", "Quot.sound"].contains (toString n) do
        throw (IO.userError s!"发现不允许的公理 {n}")
    pending := pending ++ deps ci
  IO.println s!"{mod}：{roots.size} 个定理常量，传递闭包 {seen.size} 个常量，未发现 partial、unsafe 或白名单外公理"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := args.toArray.map String.toName
  let top := "ChanExplore.TopZero".toName
  let env ← importModules ((mods.push top).map fun m => { module := m }) {} (level := .private)
  census env mods "Chan.Defs.Level.IsLocalCanonical".toName
  census env mods "Chan.Defs.Limits.CanonicalUniqueSpec".toName
  checkProofs env top
