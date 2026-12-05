import EnvGates

open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := args.toArray.map String.toName
  let env ← importModules (mods.map fun m => { module := m }) {} (level := .private)
  let decls := env.constants.fold (init := #[]) fun a n ci => Id.run do
    let some i := env.getModuleIdxFor? n | return a
    let m := env.allImportedModuleNames[i.toNat]!
    if mods.contains m then return a.push (m,n,ci) else return a
  for (m,n,ci) in decls do
    if FM.lockedMod m then
      match FM.statement env ⟨m,n,ci⟩ with
      | .ok j => IO.println (Json.arr #[toJson "lock",toJson n.toString,toJson m.toString,j]).compress
      | .error e => throw (IO.userError s!"{n}: {e}")
  let ds := decls.map fun (m,n,ci) => (m,n,ci.getUsedConstantsAsSet)
  for target in [`Chan.Defs.Level.IsLocalCanonical,`Chan.Defs.Limits.CanonicalUniqueSpec] do
    let mut reached : NameSet := {target}
    repeat
      let mut changed := false
      for (_,n,refs) in ds do
        if !reached.contains n && refs.any reached.contains then
          changed := true
          reached := reached.insert n
      unless changed do break
    for (m,n,refs) in ds do
      if n != target && reached.contains n then
        IO.println (Json.arr #[toJson "ref",toJson target.toString,toJson m.toString,toJson n.toString,toJson (refs.contains target)]).compress
