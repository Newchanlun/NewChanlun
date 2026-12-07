import Lean

open Lean

def exprExactEq : Expr → Expr → Bool
  | .bvar i, .bvar j => i == j
  | .fvar i, .fvar j => i == j
  | .mvar i, .mvar j => i == j
  | .sort u, .sort v => u == v
  | .const n1 us1, .const n2 us2 => n1 == n2 && us1 == us2
  | .app f1 a1, .app f2 a2 => exprExactEq f1 f2 && exprExactEq a1 a2
  | .lam n1 t1 b1 i1, .lam n2 t2 b2 i2 =>
    n1.eraseMacroScopes == n2.eraseMacroScopes && i1 == i2 && exprExactEq t1 t2 && exprExactEq b1 b2
  | .forallE n1 t1 b1 i1, .forallE n2 t2 b2 i2 =>
    n1.eraseMacroScopes == n2.eraseMacroScopes && i1 == i2 && exprExactEq t1 t2 && exprExactEq b1 b2
  | .letE n1 t1 v1 b1 nd1, .letE n2 t2 v2 b2 nd2 =>
    n1.eraseMacroScopes == n2.eraseMacroScopes && nd1 == nd2 && exprExactEq t1 t2 && exprExactEq v1 v2 && exprExactEq b1 b2
  | .lit l1, .lit l2 => l1 == l2
  | .mdata _ b1, b2 => exprExactEq b1 b2
  | b1, .mdata _ b2 => exprExactEq b1 b2
  | .proj n1 i1 b1, .proj n2 i2 b2 => n1 == n2 && i1 == i2 && exprExactEq b1 b2
  | _, _ => false

def collectAxioms (env : Environment) (n : Name) : NameSet :=
  let rec go (todo : List Name) (visited : NameSet) (axioms : NameSet) (fuel : Nat) : NameSet :=
    match fuel, todo with
    | 0, _ | _, [] => axioms
    | fuel + 1, c :: rest =>
      if visited.contains c then go rest visited axioms fuel
      else
        let visited := visited.insert c
        match env.find? c with
        | none => go rest visited axioms fuel
        | some (.axiomInfo _) => go rest visited (axioms.insert c) fuel
        | some info =>
          let cs := info.type.getUsedConstants.toList ++
            (match info.value? with | some v => v.getUsedConstants.toList | none => [])
          go (cs ++ rest) visited axioms fuel
  go [n] {} {} 100000

def main (args : List String) : IO Unit := do
  let [frozenMod, implMod] := args | throw (IO.userError "need 2 module names")
  initSearchPath (← findSysroot)
  let envF ← importModules #[{ module := frozenMod.toName }] {} (loadExts := false) (level := .private)
  let envI ← importModules #[{ module := implMod.toName }] {} (loadExts := false) (level := .private)
  let envIPub ← importModules #[{ module := implMod.toName }] {} (loadExts := false) (level := .exported)
  let some idxF := envF.getModuleIdx? frozenMod.toName | throw (IO.userError "frozen mod missing")
  let some idxI := envI.getModuleIdx? implMod.toName | throw (IO.userError "impl mod missing")
  let namesF := envF.header.moduleData[idxF.toNat]!.constNames.toList.filter (fun n => !isPrivateName n && !n.isInternal)
  let namesI := envI.header.moduleData[idxI.toNat]!.constNames.toList.filter (fun n =>
    !isPrivateName n && !n.isInternal && (`Chan.Proofs.SymmetryBasics).isPrefixOf n)
  IO.println s!"Frozen public count: {namesF.length}"
  IO.println s!"Impl public count:   {namesI.length}"
  let extra := namesI.filter (fun n => !namesF.contains n)
  let missing := namesF.filter (fun n => !namesI.contains n)
  if !extra.isEmpty then IO.println s!"EXTRA PUBLIC: {extra}"
  if !missing.isEmpty then IO.println s!"MISSING PUBLIC: {missing}"
  let mut mismatches := 0
  let allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]
  for n in namesF do
    let some ciF := envF.find? n | continue
    let some ciI := envI.find? n | continue
    let lpEq := ciF.levelParams == ciI.levelParams
    let tyEq := exprExactEq ciF.type ciI.type
    let mut valOk := true
    let mut kind := "thm"
    match ciF, ciI with
    | .defnInfo dF, .defnInfo dI =>
      kind := "def"
      valOk := exprExactEq dF.value dI.value && (envIPub.find? n matches some (.defnInfo _))
    | .thmInfo _, .thmInfo _ =>
      kind := "thm"
      let axs := (collectAxioms envI n).toList
      let bad := axs.filter (fun a => !allowedAxioms.contains a)
      if !bad.isEmpty then
        IO.println s!"BAD AXIOMS in {n}: {bad}"
        mismatches := mismatches + 1
    | _, _ =>
      valOk := false
    if !(lpEq && tyEq && valOk) then
      IO.println s!"MISMATCH {n} ({kind}): lpEq={lpEq} tyEq={tyEq} valOk={valOk}"
      IO.println s!"  F params: {ciF.levelParams}"
      IO.println s!"  I params: {ciI.levelParams}"
      mismatches := mismatches + 1
  if extra.isEmpty && missing.isEmpty && mismatches == 0 then
    IO.println "EXACT_MATCH_OK"
  else
    IO.println s!"FAILED mismatches={mismatches} extra={extra.length} missing={missing.length}"
    IO.Process.exit 1
