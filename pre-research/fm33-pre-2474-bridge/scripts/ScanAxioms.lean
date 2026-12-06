import Lean
import ChanExplore.PenBridgeSegLand

open Lean

#eval show MetaM Unit from do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Quot.sound, ``Classical.choice]
  let targets : Array Name := #[`ChanExplore.PenBridgeCore, `ChanExplore.PenBridgeSegLand]
  let mut total := 0
  let mut totalPriv := 0
  for mod in targets do
    let some idx := env.getModuleIdx? mod | throwError "模块缺失: {mod}"
    let mut modCount := 0
    let mut modPriv := 0
    let mut names : Array Name := #[]
    for (n, ci) in env.constants.toList do
      if env.getModuleIdxFor? n == some idx && ci matches .thmInfo _ then
        names := names.push n
    names := names.qsort (fun a b => a.toString < b.toString)
    for n in names do
      let ax ← collectAxioms n
      let some ci := env.find? n | throwError "常量缺失: {n}"
      let lvls := ci.levelParams
      IO.println s!"AXIOM {mod} | {n} | levels={lvls} | axioms={ax.toList}"
      unless ax.all (fun a => allowed.contains a) do
        throwError "越界公理: {n} -> {ax.toList}"
      modCount := modCount + 1
      total := total + 1
      if n.isInternal || n.toString.startsWith "_private." then
        modPriv := modPriv + 1
        totalPriv := totalPriv + 1
    IO.println s!"SUMMARY {mod} | theorems={modCount} | private_or_internal={modPriv} | public={modCount - modPriv}"
    if modCount == 0 then throwError "空模块: {mod}"
  IO.println s!"TOTAL theorems={total} | private_or_internal={totalPriv} | public={total - totalPriv} | violations=0"
