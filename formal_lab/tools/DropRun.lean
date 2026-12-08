module

import Lean
import ChanLabTools.Drop
meta import ChanLabTools.Drop

open Lean Meta ChanLabTools.Drop

private unsafe def search (name : Name) (targets expected : Array Nat) (lo : Nat) : MetaM Unit := do
  let term ← mkTest name
  let cases ← try evalExpr Cases (mkConst ``Cases) term
    catch e => throwError m!"evaluation: {e.toMessageData}"
  describeModel name
  runtime cases targets expected lo

private unsafe def runIn (modules : Array Name) (action : MetaM Unit) (extensions := false) : IO Unit := do
  let env := (← Lean.importModules (modules.map fun m => { module := m }) {}
    (level := .private) (loadExts := extensions)).setExporting false
  let options := maxRecDepth.set (maxHeartbeats.set {} 6000000) 2048
  discard <| action.run'.toIO {fileName := "去前提", fileMap := default, options} {env}

public unsafe def main (args : List String) : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  match args with
  | "inventory" :: wanted :: renderTerms :: checkShape :: modules =>
    let mods := modules.toArray.map String.toName
    runIn mods (inventory mods wanted (renderTerms == "yes") (checkShape == "yes"))
  | "search" :: mod :: name :: lo :: expected :: slots =>
    Lean.enableInitializersExecution
    let some lo := lo.toNat? | throw (IO.userError "无效的搜索下界")
    let expected := (expected.splitOn ",").toArray.map String.toNat!
    let targets := slots.toArray.map String.toNat!
    try
      runIn #[`ChanLabTools.Drop, mod.toName] (search name.toName targets expected lo) true
    catch e => output <| obj [("error", toJson e.toString)]
  | _ => throw (IO.userError "去前提程序需由 sm.py 调用")
  return 0
