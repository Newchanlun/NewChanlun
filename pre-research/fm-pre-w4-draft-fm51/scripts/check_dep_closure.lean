import Lean
import Chan.Hypotheses.Dynamics

open Lean

def packageRoots : List Name :=
  [`Chan, `ChanChallenge, `ChanDyn, `ChanTest, `ChanExplore]

def expandConsts (info : ConstantInfo) (acc : Array Name) : Array Name :=
  let acc := info.type.foldConsts acc fun n a => a.push n
  match info with
  | .defnInfo d => d.value.foldConsts acc fun n a => a.push n
  | .opaqueInfo d => d.value.foldConsts acc fun n a => a.push n
  | .thmInfo d => d.value.foldConsts acc fun n a => a.push n
  | .inductInfo d => d.ctors.foldl (fun a c => a.push c) acc
  | _ => acc

def pkgClosure (env : Environment) (root : Name) : List (Name × Name) := Id.run do
  let mut todo := #[root]
  let mut seen : NameHashSet := {}
  let mut out : Array (Name × Name) := #[]
  let mut cursor := 0
  while h : cursor < todo.size do
    let c := todo[cursor]
    cursor := cursor + 1
    if seen.contains c then continue
    seen := seen.insert c
    if let some idx := env.getModuleIdxFor? c then
      let depMod := env.header.moduleNames[idx]!
      if packageRoots.contains depMod.getRoot then
        if c != root then
          out := out.push (depMod, c)
        if let some info := env.find? c then
          todo := expandConsts info todo
  return out.toList.mergeSort (fun a b => a.2.toString < b.2.toString)

def kindOf (info : ConstantInfo) : String :=
  match info with
  | .axiomInfo _ => "axiom"
  | .defnInfo d => match d.hints with | .abbrev => "abbrev" | _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quot"

def targets : List Name :=
  [ `Chan.Hypotheses.LivenessHyp,
    `Chan.Hypotheses.InertiaHyp,
    `Chan.Hypotheses.ExhaustionHyp,
    `Chan.Hypotheses.PullbackHyp,
    `Chan.Hypotheses.LinearPullbackHyp,
    `Chan.Hypotheses.SymUnimodalBarGroupHyp,
    `Chan.Hypotheses.DivReturnsToCenterHyp,
    `Chan.Hypotheses.EfficientPriceMarket,
    `Chan.Hypotheses.NonIdenticalTrading,
    `Chan.Hypotheses.DynamicsHypBundle ]

#eval show IO Unit from do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Chan.Hypotheses.Dynamics }] {} (level := .private)
  for t in targets do
    match env.find? t with
    | none => IO.println s!"MISSING {t}"
    | some info =>
      let deps := pkgClosure env t
      let mods := (deps.map Prod.fst).eraseDups
      IO.println s!"DECL {t} | kind={kindOf info} | pkg_dep_count={deps.length} | dep_mods={mods}"
      for (m, c) in deps do
        IO.println s!"  DEP {m} :: {c}"
