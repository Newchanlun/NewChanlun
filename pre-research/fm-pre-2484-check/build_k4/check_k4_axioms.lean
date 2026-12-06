
import Lean
import Chan.Proofs.DynamicsCrossing
import ChanTest.DynamicsCrossingWitnesses

open Lean

#eval show MetaM Unit from do
  let env ← getEnv
  let whitelist : List Name := [`propext, `Classical.choice, `Quot.sound]
  let prefixes : List Name := [`Chan.Proofs.DynamicsCrossing, `ChanTest.DynamicsCrossingWitnesses]
  let mut thms : Array (Name × Array Name) := #[]
  let mut defs : Array (Name × String) := #[]
  for (n, info) in env.constants.map₁.toList do
    if prefixes.any (fun p => p.isPrefixOf n) then
      if !n.isInternal && !n.isInternalDetail then
        match info with
        | .thmInfo _ =>
          let axs ← Lean.collectAxioms n
          thms := thms.push (n, axs)
        | .defnInfo _ => defs := defs.push (n, "def")
        | .axiomInfo _ => defs := defs.push (n, "axiom")
        | _ => defs := defs.push (n, "other")
  let sortedThms := thms.qsort (fun a b => a.1.toString < b.1.toString)
  let sortedDefs := defs.qsort (fun a b => a.1.toString < b.1.toString)
  IO.println s!"TRIAL_THEOREM_COUNT={sortedThms.size}"
  for (n, axs) in sortedThms do
    let bad := axs.filter (fun a => !whitelist.contains a)
    IO.println s!"THM {n} AXIOMS={axs.toList} NON_WHITELIST={bad.toList}"
  IO.println s!"TRIAL_DEF_COUNT={sortedDefs.size}"
  for (n, k) in sortedDefs do
    IO.println s!"DEF {k} {n}"
