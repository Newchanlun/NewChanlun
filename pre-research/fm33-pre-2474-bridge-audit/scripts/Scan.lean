import Lean
import ChanExplore.PenBridgeCore
import ChanExplore.PenBridgeSegLand
open Lean
#eval show MetaM Unit from do
  let e ← getEnv
  let allow := [``propext, ``Quot.sound, ``Classical.choice]
  for mod in [`ChanExplore.PenBridgeCore, `ChanExplore.PenBridgeSegLand] do
    let some ix := e.getModuleIdx? mod | throwError "缺模块"
    let mut ts := #[]
    for (n, c) in e.constants.toList do
      if e.getModuleIdxFor? n == some ix && c matches .thmInfo _ then ts := ts.push n
    let mut priv := 0
    let mut generated := 0
    for n in ts.qsort (fun a b => toString a < toString b) do
      let xs ← collectAxioms n
      if isPrivateName n then priv := priv + 1
      if (toString n).contains ".eq_" || (toString n).endsWith ".eq_def" || (toString n).contains "._proof_" then generated := generated + 1
      IO.println s!"{n}  {xs.toList}"
      unless xs.all (fun a => allow.contains a) do throwError "额外公理 {n} {xs}"
    if ts.isEmpty then throwError "没有定理"
    IO.println s!"汇总 {mod} 定理={ts.size} 私名={priv} 方程或辅助证明名={generated}"
