import Lean
import Chan.Proofs.LevelTowerBasics
import ChanTest.LevelTowerWitnesses
import Chan.Proofs.FractalBasics
import ChanTest.FractalBasicsWitnesses
import Chan.Proofs.ForceSpecBasics
import ChanTest.ForceSpecWitnesses
import ChanTest.ForceSpecOnlineWitness

open Lean Elab Command

/-! 对七个模块里每条公开、非自动生成的定理与定义收集公理。 -/

run_cmd do
  let env ← getEnv
  let mods := [`Chan.Proofs.LevelTowerBasics, `ChanTest.LevelTowerWitnesses,
    `Chan.Proofs.FractalBasics, `ChanTest.FractalBasicsWitnesses,
    `Chan.Proofs.ForceSpecBasics, `ChanTest.ForceSpecWitnesses,
    `ChanTest.ForceSpecOnlineWitness]
  let idxs := mods.filterMap env.getModuleIdx?
  let ok : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut nThm := 0
  let mut nDef := 0
  let mut bad : Array String := #[]
  let mut lines : Array String := #[]
  for (n, ci) in env.constants.toList do
    match env.getModuleIdxFor? n with
    | some i =>
      if idxs.contains i && !isPrivateName n && !n.isInternalDetail then
        let isThm := ci matches .thmInfo _
        let isDef := ci matches .defnInfo _
        if isThm || isDef then
          let axs ← liftCoreM <| Lean.collectAxioms n
          if isThm then nThm := nThm + 1 else nDef := nDef + 1
          lines := lines.push s!"{n}\t{if isThm then "theorem" else "def"}\t{axs.toList}"
          if axs.any (fun a => !ok.contains a) then
            bad := bad.push s!"{n}: {axs.toList}"
    | none => pure ()
  IO.FS.writeFile "/var/tmp/fm-pre-verify-2655-r1/axioms.tsv"
    (String.intercalate "\n" (lines.qsort (· < ·)).toList ++ "\n")
  logInfo m!"theorems={nThm} defs={nDef} bad={bad.size} {bad}"
