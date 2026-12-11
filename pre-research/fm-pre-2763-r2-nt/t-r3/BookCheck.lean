import LedgerChoice
import RealTickets
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Level Chan.Defs.Signal
open Chan.Exec R2.TopCase
namespace TBook
def readBook (on : Bool) :=
  match execLevelTower? (cfg rS) (big.take 790) with
  | none => none
  | some t => (Decomposition.ofTowerStage? t 1 (certifyWindow on rS 1 0 7)).map fun (d : Decomposition Int) =>
    (d.origin, d.ledger.centers.length,
      d.ledger.centers[0]?.map (fun (z : Chan.Defs.Center Int) => z.thirdAt .down d.steps 7),
      thirdPoint d .down 9, phaseAt d 9 == some Phase.departure, phaseAt d 7 == some Phase.oscillation)
#eval show IO Unit from do
  let a := readBook false
  let b := readBook true
  unless a == some (0,0,none,false,false,false) &&
    b == some (0,1,some true,true,true,true) do throw (IO.userError "同塔两账对照不符")
  IO.println (repr (a,b))
end TBook
