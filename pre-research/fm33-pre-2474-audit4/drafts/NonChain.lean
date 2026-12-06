import ChanTest.Table2474Input
import ChanTest.ClosedFixtures
import ChanExplore.ComboGateWellFormed
open Chan.Defs.Alt Chan.Defs.Base FM33.Table2474 FM33.ComboGate FM33.Step4
namespace FM33.Audit4
def basePens := FM33.Eval.fromDir .down v79_upper
def displacedPens := (FM33.Eval.fromDir .down ([20,0] ++ v79_upper)).drop 2
def broken := basePens.take 4 ++ (displacedPens.drop 4).take 1 ++ basePens.drop 5
def synopsis (p : List (Pen Int)) := p.map fun x => (x.dir,x.range.lo,x.range.hi)
def ends (t : List SegRow) := t.map fun r => (r.1,r.2.1,r.2.2.isSome)
#eval ends (runGateNext broken 0)
#eval ends (runGateBoth broken 0)
theorem chain_premise_matters :
    synopsis broken = synopsis basePens ∧
    ¬ broken.IsChain FM33.links ∧
    (3,8,some .noGap) ∈ runGateNext broken 0 ∧
    ¬ RawSegValid broken (3,8,some .noGap) ∧
    (3,8,some .noGap) ∉ runGateBoth broken 0 := by
  unfold FM33.links
  decide +kernel
#print axioms chain_premise_matters
end FM33.Audit4
