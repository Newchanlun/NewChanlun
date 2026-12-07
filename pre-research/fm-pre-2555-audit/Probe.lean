import Research2555.Cases
import Research2555.Consistency
namespace Audit2555
open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Research2555 Research2555.Reachability Research2555.Consistency
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def net {P : Type} [LinearOrder P] (d : Decomposition P) (start stop : Nat) : Option Dir := do
  guard (start < stop)
  let a ← d.steps[start]?
  let b ← d.steps[stop-1]?
  if a.entry < b.exit then some .up else if b.exit < a.entry then some .down else none

/-- 保留 C8 的逐下标力度调用，但把方向门放在整段 b 上。 -/
def c9 {P : Type} [LinearOrder P] (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat) : Bool :=
  let trend := match side with | .up => TrendKind.downtrend | .down => TrendKind.uptrend
  decide (cut = d.origin ∧ phaseAt d cut = some .transition) &&
    d.ledger.completed.any fun b => decide (b.stop = cut ∧ classifyTrend b = some trend) &&
      match b.centers.reverse, readClose d (cut - 1), d.prices? (cut - 1) with
      | z :: prev :: _, some closing, some (_, p) =>
        decide (z.stop < cut ∧ prev.stop < z.start ∧ closing = side.flip) &&
          firstExit z side.flip p && decide (net d prev.stop z.start = some closing) &&
          (List.range (z.start - prev.stop)).any fun n =>
            let i := prev.stop + n
            (d.steps[i]?).any fun _ => judge d z i (cut - 1)
      | _, _, _ => false

def tj {P : Type} [LinearOrder P] : StrengthJudge P := fun _ _ _ _ => true
def acell (d : Decomposition Int) (r s : DirReader Int) : Bool × Bool :=
  (oscillationPointWith r d .up 3, confirmedOscBuyWith r s d 3)
def agrid (d : Decomposition Int) :=
  ([readOpen, readClose, readPrice] : List (DirReader Int)).map fun r =>
    ([readOpen,readClose,readPrice] : List (DirReader Int)).map fun s => acell d r s
def ci (d : Decomposition Int) (cut : Nat) :=
  ([readOpen,readClose,readPrice,readOpenClose,readOpenPrice,readClosePrice,readAllThree] : List (DirReader Int)).map (fun r => firstPointConn r d tj .up cut) ++ [firstPoint_noConnDir d tj .up cut,c9 d tj .up cut]
def ends (d : Decomposition Int) := d.steps.map fun s => (s.entry,s.exit)
#eval [agrid dSLSearch0, agrid dCN_cb_may_t, agrid dOscBlock, agrid dOscConfirm]
#eval [ends dFP33_def, ends dConnOpenOnly]
#eval [ci dFP33_def 9,ci dConnOpenOnly 10]
#eval [dFP33_def,dConnOpenOnly].map (fun d => d.ledger.centers.map (fun z => (z.start,z.stop)))
#eval [dSLSearch0,dCN_cb_may_t,dOscBlock,dOscConfirm].map (fun d => d.steps.length)
#eval IsCanonical Research2555.Cases.tower033_cn
#eval (firstPointConn readOpenPrice Research2555.Cases.decomp033_cn tj .down 9)
theorem grids : agrid dSLSearch0 = [[(false,false),(false,false),(false,false)],[(true,false),(true,false),(true,false)],[(true,false),(true,false),(true,false)]] ∧ agrid dCN_cb_may_t = agrid dSLSearch0 ∧ agrid dOscBlock = [[(true,false),(true,false),(true,false)],[(false,false),(false,false),(false,false)],[(true,false),(true,false),(true,false)]] ∧ agrid dOscConfirm = [[(false,false),(false,false),(false,false)],[(true,true),(true,true),(true,true)],[(true,true),(true,true),(true,true)]] := by decide +kernel
theorem twoWindows : ci dFP33_def 9 = [false,true,true,false,false,true,false,true,true] ∧ ci dConnOpenOnly 10 = [true,false,true,false,true,false,false,true,true] ∧ dFP33_def.ledger.centers.map (fun z => (z.start,z.stop)) = [(0,3),(5,8)] ∧ dConnOpenOnly.ledger.centers.map (fun z => (z.start,z.stop)) = [(0,4),(6,9)] := by decide +kernel
#print axioms grids
#print axioms twoWindows
end Audit2555
