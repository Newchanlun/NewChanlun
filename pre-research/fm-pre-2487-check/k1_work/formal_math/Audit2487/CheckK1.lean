import Audit2487.AllLaws
import Audit2487.Extra
import Audit2487.Suffix
import Audit2487.Termination
import Audit2487.Witnesses
import Lean

open Lean

run_elab do
  let e ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut items : Array (String × Name × String × String × Array Name × Bool) := #[]
  for (n, c) in e.constants.toList do
    let some i := e.getModuleIdxFor? n | continue
    let mod := e.allImportedModuleNames[i.toNat]!
    unless mod.toString.startsWith "Audit2487." do continue
    let kind := match c with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "def"
      | .axiomInfo _ => "axiom"
      | .inductInfo _ => "induct"
      | .ctorInfo _ => "ctor"
      | .recInfo _ => "rec"
      | .opaqueInfo _ => "opaque"
      | .quotInfo _ => "quot"
    if kind == "axiom" then
      throwError m!"FORBIDDEN AXIOM: {n}"
    if c.isUnsafe then
      throwError m!"UNSAFE IN AUDIT2487: {mod} {n}"
    let axs ← if c.isTheorem || c.isDefinition then collectAxioms n else pure #[]
    for ax in axs do
      unless allowed.contains ax do
        throwError m!"DISALLOWED AXIOM: {n} uses {ax}"
    let tyStr := toString (← Meta.ppExpr c.type)
    items := items.push (mod.toString, n, kind, tyStr, axs, c.isUnsafe)
  let sorted := items.qsort (fun a b =>
    if a.1 != b.1 then a.1 < b.1 else a.2.1.toString < b.2.1.toString)
  for (mod, n, kind, tyStr, axs, isU) in sorted do
    logInfo m!"ITEM | {mod} | {kind} | {n} | unsafe={isU} | axioms={axs.toList} | type={tyStr}"
