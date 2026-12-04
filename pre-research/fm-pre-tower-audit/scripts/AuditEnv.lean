import Lean

open Lean

private def origin (env : Environment) (n : Name) : Name :=
  (env.getModuleIdxFor? n).map (fun i => env.allImportedModuleNames[i.toNat]!) |>.getD .anonymous

private def usedConsts (ci : ConstantInfo) : Array Name := Id.run do
  let mut res := #[]
  for d in ci.getUsedConstantsAsSet do
    res := res.push d
  return res

private def runCensus (env : Environment) (label : String) (modules : Array Name) (seed : Name) : IO Unit := do
  unless (env.find? seed).isSome do
    throw (IO.userError s!"Missing target {seed}")
  let decls := env.constants.fold (init := #[]) fun acc n ci =>
    let m := origin env n
    if modules.contains m then acc.push (m, n, usedConsts ci) else acc
  IO.println s!"[{label}] target={seed} (modules={modules.size}, constants={decls.size})"
  let mut hits : NameSet := {seed}
  for _ in [:decls.size + 1] do
    let mut changed := false
    for (_, n, ds) in decls do
      if !hits.contains n && ds.any hits.contains then
        hits := hits.insert n
        changed := true
    unless changed do break
  let mut lines := #[]
  for (m, n, ds) in decls do
    if n != seed && hits.contains n then
      let via := ds.filter (fun d => d != n && hits.contains d)
      let kind := if via.contains seed then "direct" else "indirect"
      lines := lines.push s!"  {m}\t{n}\t{kind}\tvia=[{String.intercalate ", " (via.toList.map toString)}]"
  for line in lines.qsort (· < ·) do
    IO.println line
  IO.println s!"  => total referrers = {lines.size}"

private def auditTopZeroClosure (env : Environment) : IO Unit := do
  let mod := `ChanExplore.TopZero
  let mut allDecls : Array (Name × String × ConstantInfo) := #[]
  for (n, ci) in env.constants.map₁.toList do
    if origin env n == mod then
      let k := match ci with
        | .thmInfo _ => "thm"
        | .defnInfo _ => "def"
        | .opaqueInfo _ => "opaque"
        | .axiomInfo _ => "axiom"
        | .inductInfo _ => "induct"
        | .ctorInfo _ => "ctor"
        | .recInfo _ => "rec"
        | .quotInfo _ => "quot"
      allDecls := allDecls.push (n, k, ci)
  allDecls := allDecls.qsort (fun a b => a.1.toString < b.1.toString)
  let thms := allDecls.filter (fun x => x.2.1 == "thm")
  let pubThms := thms.filter (fun x => !isPrivateName x.1 && !x.1.isInternal)
  IO.println s!"=== ChanExplore.TopZero declarations: total={allDecls.size}, thm={thms.size}, non-private-non-internal thm={pubThms.size} ==="
  for (n, k, _) in allDecls do
    if !n.isInternal || k == "thm" then
      IO.println s!"  [{k}] {n} (private={isPrivateName n})"

  -- Traverse transitive closure from ALL constants in ChanExplore.TopZero (both thms and defs)
  let mut pending : Array Name := allDecls.map (·.1)
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  let mut opaques : Array Name := #[]
  let mut nonSafeDefs : Array (Name × String) := #[]
  let mut partials : Array Name := #[]
  let mut unsafes : Array Name := #[]
  let mut implBys : Array (Name × Name) := #[]
  let mut externs : Array Name := #[]
  while let some n := pending.back? do
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    if ci.isPartial then partials := partials.push n
    if ci.isUnsafe then unsafes := unsafes.push n
    if let some impl := Compiler.getImplementedBy? env n then
      implBys := implBys.push (n, impl)
    if isExtern env n then
      externs := externs.push n
    match ci with
    | .axiomInfo _ => axioms := axioms.push n
    | .opaqueInfo oi =>
      opaques := opaques.push n
      if oi.isUnsafe then unsafes := unsafes.push n
    | .defnInfo di =>
      match di.safety with
      | .safe => pure ()
      | .unsafe => nonSafeDefs := nonSafeDefs.push (n, "unsafe")
      | .partial => nonSafeDefs := nonSafeDefs.push (n, "partial")
    | _ => pure ()
    pending := pending ++ usedConsts ci
  IO.println s!"=== Transitive closure of ALL ChanExplore.TopZero decls: {seen.size} constants ==="
  IO.println s!"  axioms ({axioms.size}): {axioms.qsort (·.toString < ·.toString)}"
  IO.println s!"  isPartial ({partials.size}): {partials}"
  IO.println s!"  isUnsafe ({unsafes.size}): {unsafes}"
  IO.println s!"  nonSafeDefs ({nonSafeDefs.size}): {nonSafeDefs}"
  IO.println s!"  opaques ({opaques.size}): {opaques.qsort (·.toString < ·.toString)}"
  IO.println s!"  implemented_by ({implBys.size}): {implBys.qsort (fun a b => a.1.toString < b.1.toString)}"
  IO.println s!"  extern ({externs.size}): {externs.qsort (·.toString < ·.toString)}"

  -- Also check theorem-only transitive closure (matching AuditDeps.lean)
  let mut pendingT : Array Name := thms.map (·.1)
  let mut seenT : Std.HashSet Name := {}
  let mut axiomsT : Array Name := #[]
  let mut opaquesT : Array Name := #[]
  let mut nonSafeDefsT : Array (Name × String) := #[]
  while let some n := pendingT.back? do
    pendingT := pendingT.pop
    if seenT.contains n then continue
    seenT := seenT.insert n
    let some ci := env.find? n | continue
    match ci with
    | .axiomInfo _ => axiomsT := axiomsT.push n
    | .opaqueInfo _ => opaquesT := opaquesT.push n
    | .defnInfo di =>
      match di.safety with
      | .safe => pure ()
      | .unsafe => nonSafeDefsT := nonSafeDefsT.push (n, "unsafe")
      | .partial => nonSafeDefsT := nonSafeDefsT.push (n, "partial")
    | _ => pure ()
    pendingT := pendingT ++ usedConsts ci
  IO.println s!"=== Transitive closure of ChanExplore.TopZero THMS ONLY: {seenT.size} constants ==="
  IO.println s!"  axioms ({axiomsT.size}): {axiomsT.qsort (·.toString < ·.toString)}"
  IO.println s!"  opaques ({opaquesT.size}): {opaquesT.qsort (·.toString < ·.toString)}"
  IO.println s!"  nonSafeDefs ({nonSafeDefsT.size}): {nonSafeDefsT}"

  -- Also list all constants in Chan.Defs.Level.Canonical and Chan.Defs.Limits.Liveness
  IO.println "=== Constants in Chan.Defs.Level.Canonical ==="
  let mut canConsts : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    if origin env n == `Chan.Defs.Level.Canonical then
      canConsts := canConsts.push n
  for n in canConsts.qsort (·.toString < ·.toString) do
    IO.println s!"  {n}"

  -- Check universe parameters of key defs
  IO.println "=== Key signatures & universe params ==="
  for nm in #[`Chan.Defs.Level.IsLocalCanonical, `PreTower.TopZero.IsTopZeroCanonical,
              `Chan.Defs.Level.carryNineRule, `Chan.Defs.Level.noCapRule,
              `Chan.Defs.Level.sameLevelRule, `Chan.Defs.Limits.CanonicalUniqueSpec] do
    if let some ci := env.find? nm then
      IO.println s!"  {nm} : levelParams={ci.levelParams}"
      IO.println s!"    type={ci.type}"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  -- args are split by "--" into groups: chan36 -- chanRoot+rest -- explore
  let mut chan36 : Array Name := #[]
  let mut otherProd : Array Name := #[]
  let mut explore : Array Name := #[]
  let mut stage := 0
  for a in args do
    if a == "SEP" then stage := stage + 1
    else if stage == 0 then chan36 := chan36.push a.toName
    else if stage == 1 then otherProd := otherProd.push a.toName
    else explore := explore.push a.toName
  let allMods := chan36 ++ otherProd ++ explore
  let env ← importModules (allMods.map fun m => { module := m }) {} (level := .private)
  let targets := #[`Chan.Defs.Level.IsLocalCanonical, `Chan.Defs.Level.IsCanonical,
                   `Chan.Defs.Level.LocalCanonicalDecomp, `Chan.Defs.Limits.CanonicalUniqueSpec,
                   `Chan.Defs.Level.CanonicalDecomp]
  IO.println "=== CENSUS 1: Chan/ (36 modules) ==="
  for t in targets do runCensus env "Chan36" chan36 t
  IO.println "=== CENSUS 2: Chan + ChanTest + ChanDyn + ChanChallenge ==="
  for t in targets do runCensus env "AllNonExplore" (chan36 ++ otherProd) t
  IO.println "=== CENSUS 3: ALL modules including ChanExplore ==="
  for t in targets do runCensus env "AllIncludingExplore" allMods t
  auditTopZeroClosure env
