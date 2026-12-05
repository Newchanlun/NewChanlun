import Lean

open Lean Meta

private def row (tag : String) (items : List Json) : Json :=
  .arr (#[toJson tag] ++ items.toArray)

private def canonicalName : Name → Json
  | .anonymous => .null
  | .str p s => row "str" [canonicalName p, toJson s]
  | .num p n => row "num" [canonicalName p, toJson n]

private def levelCode (params : List Name) : Level → Except String Json
  | .zero => pure (row "zero" [])
  | .succ a => return row "succ" [← levelCode params a]
  | .max a b => return row "max" [← levelCode params a, ← levelCode params b]
  | .imax a b => return row "imax" [← levelCode params a, ← levelCode params b]
  | .param n =>
    if params.contains n then pure (row "param" [toJson (params.idxOf n)])
    else .error s!"undeclared level param {n}"
  | .mvar _ => .error "mvar"

private def binderCode : BinderInfo → Json
  | .default => toJson (0 : Nat)
  | .implicit => toJson (1 : Nat)
  | .strictImplicit => toJson (2 : Nat)
  | .instImplicit => toJson (3 : Nat)

private def exprCode (params : List Name) : Expr → Except String Json
  | .bvar i => pure (row "bvar" [toJson i])
  | .fvar _ | .mvar _ => .error "open expr"
  | .sort u => return row "sort" [← levelCode params u]
  | .const n us => return row "const" [canonicalName n, toJson (← us.mapM (levelCode params))]
  | .app f a => return row "app" [← exprCode params f, ← exprCode params a]
  | .lam _ t b i => return row "lam" [binderCode i, ← exprCode params t, ← exprCode params b]
  | .forallE _ t b i => return row "forall" [binderCode i, ← exprCode params t, ← exprCode params b]
  | .letE _ t v b nondep =>
    return row "let" [toJson nondep, ← exprCode params t, ← exprCode params v, ← exprCode params b]
  | .lit (.natVal n) => pure (row "nat" [toJson n])
  | .lit (.strVal s) => pure (row "string" [toJson s])
  | .mdata _ b => exprCode params b
  | .proj n i b => return row "proj" [canonicalName n, toJson i, ← exprCode params b]

private def statement (env : Environment) (name : Name) (info : ConstantInfo) : Except String Json := do
  let params := info.levelParams
  let value ← (do
    match info with
    | .defnInfo d =>
      let hint := match d.hints with
        | .opaque => "opaque"
        | .abbrev => "abbrev"
        | .regular .. => "regular"
      let safety := if info.isUnsafe then "unsafe" else if info.isPartial then "partial" else "safe"
      let reducibility := match getReducibilityStatusCore env name with
        | .reducible => "reducible"
        | .semireducible => "semireducible"
        | .implicitReducible => "implicitReducible"
        | .instanceReducible => "instanceReducible"
        | .irreducible => "irreducible"
      return row "definition" [toJson hint, toJson safety, toJson reducibility, ← exprCode params d.value]
    | .opaqueInfo d => return row "opaque" [toJson d.isUnsafe, ← exprCode params d.value]
    | .thmInfo _ => pure (row "theorem" [])
    | .axiomInfo d => pure (row "axiom" [toJson d.isUnsafe])
    | .inductInfo d => pure (row "inductive" [toJson d.numParams, toJson d.numIndices,
        toJson (d.ctors.map canonicalName), toJson (d.all.map canonicalName)])
    | .ctorInfo d => pure (row "constructor" [canonicalName d.induct, toJson d.cidx,
        toJson d.numParams, toJson d.numFields])
    | .recInfo _ => pure (row "recursor" [])
    | .quotInfo _ => pure (row "quotient" []))
  return row "FM-lock-v3" [canonicalName name, toJson params.length,
    ← exprCode params info.type, value]

private def lockedMod (mod : Name) : Bool :=
  [`Chan.Defs, `Chan.Hypotheses, `Chan.Audit.Literal, `ChanChallenge].any fun lane => lane.isPrefixOf mod

private def origin (env : Environment) (n : Name) : Name :=
  (env.getModuleIdxFor? n).map (fun i => env.allImportedModuleNames[i.toNat]!) |>.getD .anonymous

private def deps (ci : ConstantInfo) : Array Name := Id.run do
  let mut result := #[]
  for d in ci.getUsedConstantsAsSet do
    result := result.push d
  return result

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := (args.filter fun s => !s.isEmpty).toArray.map String.toName
  let env ← importModules (mods.map fun m => { module := m }) {} (level := .private)
  let chanDecls := env.constants.fold (init := #[]) fun acc n ci =>
    let m := origin env n
    if mods.contains m then acc.push (m, n, ci) else acc
  IO.println s!"INFO modules={mods.size} total_chan_consts={chanDecls.size}"
  for (modName, cName, cInfo) in chanDecls do
    if lockedMod modName then
      match statement env cName cInfo with
      | .ok j =>
        IO.println <| (row "lock" [toJson cName.toString, toJson modName.toString, j]).compress
      | .error err =>
        IO.println <| (row "lock_err" [toJson cName.toString, toJson modName.toString, toJson err]).compress
  let targets : List Name := [
    `Chan.Defs.Level.IsLocalCanonical,
    `Chan.Defs.Level.IsCanonical,
    `Chan.Defs.Level.LocalCanonicalDecomp,
    `Chan.Defs.Level.isLocalCanonical_eq_of_sameCuts,
    `Chan.Defs.Limits.CanonicalUniqueSpec,
    `Chan.Defs.Level.CanonicalDecomp
  ]
  let declDeps := chanDecls.map fun (m, n, ci) => (m, n, deps ci)
  for seed in targets do
    let mut hits : NameSet := {seed}
    for _ in [:declDeps.size + 1] do
      let mut changed := false
      for (_, n, ds) in declDeps do
        if !hits.contains n && ds.any hits.contains then
          hits := hits.insert n
          changed := true
      unless changed do break
    let mut directs : Array String := #[]
    let mut trans : Array String := #[]
    for (m, n, ds) in declDeps do
      if n != seed && hits.contains n then
        let via := ds.filter (fun d => d != n && hits.contains d)
        let kind := if via.contains seed then "DIRECT" else "INDIRECT"
        if kind == "DIRECT" then
          directs := directs.push s!"{m}:{n}"
        trans := trans.push s!"{kind}|{m}|{n}|{String.intercalate "," (via.toList.map toString)}"
    IO.println <| (row "refs" [toJson seed.toString, toJson (directs.qsort (· < ·)), toJson (trans.qsort (· < ·))]).compress
