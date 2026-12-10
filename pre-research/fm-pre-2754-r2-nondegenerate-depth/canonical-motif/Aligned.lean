import Compare
import Chan.Defs.Level.CarryNine
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower Chan.Proofs.TrendTypeBasics
namespace R2.CanonicalMotif
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def q : List Nat := [0,4,1,5,2,7,6,9,8,10]
def pp := (q.take 1).map (10*·) ++ (q.zip q.tail).flatMap (fun ab => q.tail.map (R2.TwoLift.interp ab.1 ab.2))
abbrev xs := prices pp
def zz : Zigzag Nat := ⟨⟨xs, by decide +kernel⟩,by decide +kernel⟩
abbrev r := carryNineRule CarryNineParams.default
def base := Stage.bottom zz.val
def marks := (List.range 10).map (9*·)
def upper := ((base.ascend .firstSegment marks).get (by decide +kernel)).2
def top := ((upper.ascend .firstSegment [0,81]).get (by decide +kernel)).2
def takeBlk (ys : List (Seg Nat)) (i : Nat) := R2.MaxLift.certified ys i [(0,3),(6,9)]
def bs := ((marks.dropLast).mapM (takeBlk base.items)).get (by decide +kernel)
def us := ([0].mapM (takeBlk upper.items)).get (by decide +kernel)
def atRight (k : Nat) (ys : List (Seg Nat)) (ms : List Nat) : Bool :=
  (ms.zip ms.tail).zipIdx.all (fun ⟨⟨i,j⟩,a⟩ =>
    r.confirmed k (ys.take j) (ms.take a).reverse i j &&
    r.confirmed k ys (ms.take a).reverse i j)
def rc : CutChain zz.val.items.length := ⟨marks, by decide +kernel, by decide +kernel, by decide +kernel⟩
def ru : CutChain zz.val.items.length := ⟨[0,81], by decide +kernel, by decide +kernel, by decide +kernel⟩
def tow : LevelTower r .firstSegment zz.val :=
 ⟨⟨[rc,ru],by decide +kernel⟩,by decide +kernel,by decide +kernel⟩
theorem canonical : ValidDecomp tow = true ∧ IsLocalCanonical tow = true := by decide +kernel
theorem aligned : tow.stages? = some ([(base,marks),(upper,[0,9])],top) ∧
    IsClassifiedChain base.items bs ∧ IsClassifiedChain upper.items us ∧
    bs.map (fun b => (b.first,b.stop)) = marks.zip marks.tail ∧
    us.map (fun b => (b.first,b.stop)) = [(0,9)] := by
  refine ⟨rfl,?_⟩
  unfold IsClassifiedChain
  decide +kernel
theorem allTenOnline :
    atRight 0 base.items marks = true ∧ atRight 1 upper.items [0,9] = true := by decide +kernel
theorem direction :
  bs.map classifyTrend = [some .uptrend,some .downtrend,some .uptrend,some .downtrend,some .uptrend,
                            some .downtrend,some .uptrend,some .downtrend,some .uptrend] ∧
  us.map classifyTrend = [some .uptrend] ∧
  bs.map classifyTrend = upper.items.map R2.TwoLift.netTrend ∧
  us.map classifyTrend = top.items.map R2.TwoLift.netTrend ∧
  (∀ s ∈ xs, s.entry ≠ s.exit ∧ s.entry = s.zigStart ∧ s.exit = s.zigEnd) := by decide +kernel
#print axioms canonical
#print axioms aligned
#print axioms allTenOnline
#print axioms direction
end R2.CanonicalMotif
