import Lean
import Chan.Proofs.CleanSplitBase
import Chan.Proofs.CenterBasics
import Chan.Proofs.InterfaceLaws
import Chan.Proofs.SymmetryBasics
open Lean Meta
def targetNames : List Name := [
  `Chan.Proofs.CenterBasics.extendsWith_mapEmb,
  `Chan.Proofs.CenterBasics.leavesDown_mapEmb,
  `Chan.Proofs.CenterBasics.leavesUp_mapEmb,
  `Chan.Proofs.CleanSplit.canSeedCenter_mapEmb,
  `Chan.Proofs.InterfaceLaws.extRun_mapEmb,
  `Chan.Proofs.InterfaceLaws.firstSeedFrom_mapEmb,
  `Chan.Proofs.InterfaceLaws.mapBarEmb_overlaps,
  `Chan.Proofs.InterfaceLaws.mapBarEmb_overlapsList,
  `Chan.Proofs.InterfaceLaws.nineAt_mapEmb,
  `Chan.Proofs.InterfaceLaws.relPos_mapEmb,
  `Chan.Proofs.InterfaceLaws.thirdAt_mapEmb,
  `Chan.Proofs.InterfaceLaws.window?_mapEmb,
  `Chan.Proofs.SymmetryBasics.sameOrderType_overlapsList?
]
run_cmd
  let env ← getEnv
  for n in targetNames do
    match env.find? n with
    | some info =>
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .defnInfo _ => "def"
        | .axiomInfo _ => "axiom"
        | _ => "other"
      let tyStr ← Elab.Command.liftTermElabM do
        let fmt ← Meta.ppExpr info.type
        pure (fmt.pretty 120)
      let modName := match env.getModuleIdxFor? n with
        | some idx => (env.header.moduleNames[idx.toNat]?).map toString |>.getD "unknown"
        | none => "unknown"
      let obj := Json.mkObj [("name", toJson n.toString), ("exists", toJson true), ("kind", toJson kind), ("module", toJson modName), ("type", toJson tyStr)]
      liftM (IO.println obj.compress)
    | none =>
      let obj := Json.mkObj [("name", toJson n.toString), ("exists", toJson false)]
      liftM (IO.println obj.compress)
