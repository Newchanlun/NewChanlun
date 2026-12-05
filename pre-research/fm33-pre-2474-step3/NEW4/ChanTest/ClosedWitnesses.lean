import ChanTest.ClosedFixtures
import ChanExplore.Compare
namespace FM33.Eval
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def compareAt (xs : List Int) (i : Nat) : Option Nat × Option Nat :=
  match (pens xs).drop i with
  | [] => (none,none)
  | f::ys => (mainIdx f.dir.flip f.start.pivot.extreme f.stop.pivot.extreme 0 ys,
              fracIdx f.dir.flip f.start.pivot.extreme f.stop.pivot.extreme 0 ys)

theorem tied_witness : compareAt [0,2,1,2,0] 1 = (some 1,none) := by decide
#print axioms tied_witness
theorem tied_minimal_slice : compareAt [2,1,2,0] 0 = (some 1,none) := by decide
#print axioms tied_minimal_slice
theorem inner_no_tie : ((pens [3,0,2,1,2,0]).drop 1).all (fun p => p.dir = .up || p.start.pivot.extreme ≠ 3) = true := by decide
#print axioms inner_no_tie
theorem inner_witness : compareAt [3,0,2,1,2,0] 0 = (none,some 3) := by decide
#print axioms inner_witness

-- 首三笔合法重叠并确实选中无缺口；最后一笔按分型种类记为向下，价格却从 1 到 2。
def rawTail := (fromDir .up [0,3,1,4,2,4,0,1,2]).drop 3
theorem raw_T2_failure :
    (match rawTail with
    | f::ys =>
      decide ((f::ys).IsChain (fun p q => p.dir ≠ q.dir ∧ p.stop.pivot = q.start.pivot) ∧
      f.dir ≠ .up ∧ f.start.pivot.extreme = 4 ∧ f.stop.pivot.extreme = 2 ∧
      observeBreakFractal .up .noGap 4 2 4 [elem f 3] [] false false ys = some .noGap ∧
      scanFractal .up 4 2 ys = none)
    | [] => false) = true := by decide
#print axioms raw_T2_failure

def candidate (n k : Nat) := let ps := (pens laterPrices).take k
  segmentBreak .main .up (ps.take n) (ps.drop n)
theorem candidate_race : candidate 3 10 = none ∧ candidate 7 10 = some .noGap ∧
    candidate 3 15 = some .secondFractal ∧ candidate 7 15 = some .noGap := by decide
#print axioms candidate_race

theorem later_loyal : loyal laterPrices (pens laterPrices) = true := by decide
#print axioms later_loyal
theorem earlier_replaces : ends 10 = [(0,7)] ∧ ends 15 = [(0,3),(3,9)] := by decide
#print axioms earlier_replaces
theorem trace_not_prefix :
    let ps := pens laterPrices
    ¬(closed .main (ps.take 10) <+: closed .main ps) := by
  dsimp only; intro h
  have g := h.map (fun s => (s.firstPen,3+s.more.length))
  have hfull : (closed .main (pens laterPrices)).map (fun s => (s.firstPen,3+s.more.length)) =
      [(0,3),(3,9)] := by decide
  rw [show (closed .main ((pens laterPrices).take 10)).map _ = [(0,7)] from earlier_replaces.1,
      hfull] at g
  exact (by decide : ¬([(0,7)] : List (Nat × Nat)) <+: [(0,3),(3,9)]) g
#print axioms trace_not_prefix
end FM33.Eval
