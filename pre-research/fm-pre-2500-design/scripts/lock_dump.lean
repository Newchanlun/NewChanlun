import Lean
import Auditor.EnvGates

open Lean Meta

def main (args : List String) : IO UInt32 := do
  let envRoot :: mods := args | return 2
  Lean.initSearchPath (← Lean.findSysroot)
  let modNames := mods.toArray.map String.toName
  let modSet : NameHashSet := modNames.foldl (fun s m => s.insert m) {}
  let env := (← Lean.importModules (modNames.map fun m => { module := m }) {} (level := .private)).setExporting false
  let entries : Array FM.Entry := (env.constants.toList.filterMap fun (name, info) => do
    let idx ← env.getModuleIdxFor? name
    let mod ← env.header.moduleNames[idx.toNat]?
    if modSet.contains mod then some { mod, name, info } else none).toArray
  let mut failed := false
  for e in entries do
    if FM.locked e then
      match FM.statement env e with
      | .error detail =>
        IO.eprintln s!"ERR {envRoot} {e.name}: {detail}"
        failed := true
      | .ok j =>
        IO.println <| (Json.arr #[toJson "lock", toJson e.name.toString, toJson e.mod.toString, j]).compress
  return if failed then 1 else 0
