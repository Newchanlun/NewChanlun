import ChanLab.Proved.Base.QuietPrefix

open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open ChanLab.Base.TernaryResidual MixedEntry QuietPrefix
namespace QuietControls

def actual (p : InitIncludePolicy) (t : PenTiePolicy) (w : List RawBar) :=
  segmentTrace .main (parsePens oldPenRule (klineNormalize p w) t) 0

example {p t h width budget q} (ok : transfer p t h width budget = some q) (u : List RawBar) :
    (actual p t (h ++ u)).isEmpty = out (u.foldl next q) := transferOK ok u

example (p : InitIncludePolicy) (x y : List RawBar) :
    (∀ u, (actual p .preferEarlier (history ++ x ++ u)).isEmpty =
      (actual p .preferEarlier (history ++ y ++ u)).isEmpty) ↔ x.foldl next .one = y.foldl next .one :=
  exactEarlier p x y

example (p : InitIncludePolicy) (u z : List RawBar) :
    (actual p .preferLater ((history ++ u) ++ z)).isEmpty = false := by
  rw [List.append_assoc]; exact (read16 p _).2

example (q : Q) (p : InitIncludePolicy) (u : List RawBar) :
    (actual p .preferEarlier ((history ++ representatives q) ++ u)).isEmpty = out (u.foldl next q) :=
  phaseReads p q u

def signatures (p : InitIncludePolicy) := [Q.zero,.one,.upper,.two,.live].map fun q =>
  ([[],[point 0],[point 1],[⟨0,2,by decide⟩,point 0]] : List (List RawBar)).map fun u =>
    (actual p .preferEarlier (history ++ representatives q ++ u)).isEmpty
example : signatures ⟨.up⟩ = [[true,true,true,true],[true,true,true,false],[true,false,true,false],
    [true,false,false,false],[false,false,false,false]] ∧ signatures ⟨.down⟩ = signatures ⟨.up⟩ := by
  constructor <;> decide +kernel

example : [⟨.up⟩,⟨.down⟩].all (fun p => decide (MixedEntry.admit p history = none ∧
    transfer p .preferEarlier history 3 6 = some .one ∧ transfer p .preferLater history 3 6 = some .live ∧
    transfer p .preferLater history 3 5 = none)) = true := by decide +kernel

example : stages.map (List.map (·.center)) =
    [[1,6,16],[1,8,16],[3,8,16],[3,10,16],[5,10,16],[5,12,16],[2,7,12,16]] := by decide +kernel

example : [Witness.left42,Witness.right42].all (fun w => decide (MixedEntry.admit ⟨.up⟩ w = none ∧
    stateAt ⟨.up⟩ w [] = .one ∧ stateAt ⟨.up⟩ w [point 0] = .zero)) = true ∧
    [Witness.left42,Witness.right42].map (fun w => (Witness.normalized w).length) = [39,41] := by
  constructor <;> decide +kernel

example : (actual ⟨.up⟩ .preferLater (Witness.left42 ++ [point 0])).isEmpty ≠
    (actual ⟨.up⟩ .preferLater (Witness.right42 ++ [point 0])).isEmpty := by decide +kernel

example {p h x y k} (hx : Graph.key? p h x = some k) (hy : Graph.key? p h y = some k) :
    Graph.nativeGraph p (h ++ x) = Graph.nativeGraph p (h ++ y) :=
  (Graph.key_sound hx).trans (Graph.key_sound hy).symm

-- 同键换了前史，候选图不必相同；突破后连安静键也不签发。
example : Graph.key? ⟨.up⟩ (seed 10) [] = some ⟨0,none,some (point 1)⟩ ∧
    Graph.key? ⟨.up⟩ history [] = some ⟨0,none,some (point 1)⟩ ∧
    Graph.nativeGraph ⟨.up⟩ (seed 10) ≠ Graph.nativeGraph ⟨.up⟩ history ∧
    Graph.key? ⟨.up⟩ history [upperInterval,point 0] = none := by
  repeat' apply And.intro
  all_goals decide +kernel

example (n : Nat) : (Graph.field (Graph.postOf ⟨.up⟩ history (lowSuffix n))).count = 2*n ∧
    ∀ u, (actual ⟨.up⟩ .preferLater (history ++ lowSuffix n ++ u)).isEmpty = false := (quietCount n).2

#print axioms priceTransfer
#print axioms exactEarlier
#print axioms sixRepairs
#print axioms Witness.noSummary
#print axioms Witness.sevenShifts
#print axioms Graph.key_sound
#print axioms quietCount
end QuietControls
