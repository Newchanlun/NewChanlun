import Chan.Defs.Base.Pen
namespace R2
open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
def word : List (Nat × Nat) :=
  [(3,5),(6,6),(1,4),(3,5),(2,3),(0,3),(1,5)]
def rawBar (dual : Bool) (q : Nat × Nat) : Bar Nat :=
  let (a,b) := if dual then (6-q.2,6-q.1) else q
  ⟨min a b,max a b,(min_le_left ..).trans (le_max_left ..)⟩
def norm (dual : Bool) (xs : List (Nat × Nat)) :=
  klineNormalize ⟨if dual then .up else .down⟩ (xs.map (rawBar dual))
def obs (dual : Bool) (xs : List (Nat × Nat)) :=
  penOnlineState (disjointFractalPenRule newPenRule) (norm dual xs) .preferEarlier
theorem tick_up_extending_cex :
    obs false word = some ⟨.up,.extending⟩ ∧
    obs false (word ++ [(1,6)]) = some ⟨.down,.forming⟩ := by decide
theorem tick_down_extending_cex :
    obs true word = some ⟨.down,.extending⟩ ∧
    obs true (word ++ [(1,6)]) = some ⟨.up,.forming⟩ := by decide
end R2

namespace R2
open Chan.Defs.Base
def trace (d : Bool) (xs : List (Nat × Nat)) :=
  let bs := norm d xs
  (bs.map (fun b => (b.range.lo,b.range.hi,b.source.first,b.source.last)),
    (penPivots (disjointFractalPenRule newPenRule) bs .preferEarlier).map (·.center))
#eval trace false word
#eval trace false (word++[(1,6)])
#eval trace true word
#eval trace true (word++[(1,6)])
end R2
