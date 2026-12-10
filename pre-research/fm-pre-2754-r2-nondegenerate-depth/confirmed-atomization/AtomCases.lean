import ConfirmedCover
import IntervalCases
namespace R2.Atomize.Cases
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Path
open Chan.Proofs.CanonicalTower Chan.Proofs.TrendTypeBasics ChanLab.Tower ChanLab.Signal
def market (v : Bool) := prices [12,10,12,10,12,10,12,10,12,10,if v then 17 else 16,11,15,
  12,20,18,22,17,20,17,20,17,20,17,20,17,20]
def row (v : Bool) := confirmedRow (carryNineRule CarryNineParams.default) 0 (market v)
def books (p : CenterPolicy) (v : Bool) := ((0 :: row v).zip (row v)).map fun (a,b) =>
  (greedyCenters p (market v) a b).map fun (c : Center Nat) => (c.start,c.stop)
theorem actualRows : ∀ v : Bool, row v = [9,17,26] ∧
    books .maxExt v = [[(0,9)],[(9,14),(14,17)],[(17,26)]] ∧
    books .minSeed v = [[(0,3),(3,6),(6,9)],[(9,12),(13,16)],[(17,20),(20,23),(23,26)]] := by
  decide +kernel

/-- 若不固定父块的极大贪心账，16 例在三个原确认块上可保留中段的上涨证书。 -/
theorem keepTrend :
    ∃ a b c : Finished (market false), IsClassifiedChain (market false) [a,b,c] ∧
      [a.stop,b.stop,c.stop] = row false ∧
      [classifyTrend a,classifyTrend b,classifyTrend c] =
        [some .consolidation,some .uptrend,some .consolidation] := by
  let a := mkFinished .maxExt (market false) 0 9 (by decide)
  let c := mkFinished .maxExt (market false) 17 26 (by decide)
  obtain ⟨b,hf,ht,hk⟩ := (R2.Interval.search_iff (market false) 9 17 .uptrend).1 (by decide +kernel)
  have ka : classifyTrend a = some .consolidation := by decide +kernel
  have kc : classifyTrend c = some .consolidation := by decide +kernel
  refine ⟨a,b,c,⟨by simp,rfl,by change some 26 = some (market false).length; decide +kernel,?_,?_⟩,?_,by simp [ka,hk,kc]⟩
  · simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨hf.symm,ht⟩
  · intro t hm; simp at hm
    rcases hm with rfl|rfl|rfl <;> simp [*]
  · rw [ht,(actualRows false).1]; rfl

/-- 17 例甚至任换合法账也无法在原中格保留类型；两例都能按实选账补切而铺满。 -/
theorem unchangedMiddleImpossible :
    ¬∃ b : Finished (market true), b.first = 9 ∧ b.stop = 17 ∧ (classifyTrend b).isSome :=
  R2.Interval.Cases.noType

private theorem specific (xs : List (Seg Nat)) (cuts : List Nat)
    (e : confirmedRow (carryNineRule CarryNineParams.default) 0 xs = cuts) (ne : cuts ≠ []) :
    ∃ bs : List (Finished (xs.take (cuts.getLastD 0))), Groups .maxExt xs (cuts.getLastD 0) 0 cuts bs ∧
      IsClassifiedChain (xs.take (cuts.getLastD 0)) bs ∧ ∀ b ∈ bs, classifyTrend b = some .consolidation := by
  subst cuts; exact defaultRow .maxExt xs ne

theorem actualRefinement (v : Bool) :
    ∃ bs : List (Finished ((market v).take 26)), Groups .maxExt (market v) 26 0 [9,17,26] bs ∧
      IsClassifiedChain ((market v).take 26) bs ∧ ∀ b ∈ bs, classifyTrend b = some .consolidation :=
  specific (market v) [9,17,26] (actualRows v).1 (by decide)

#print axioms keepTrend
#print axioms unchangedMiddleImpossible
#print axioms actualRefinement
end R2.Atomize.Cases

namespace R2.Atomize.Cases
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level ChanLab.Signal
/-- 两种标准贪心账都不是 16 例保上涨那本账。 -/
theorem greedyMiddleKinds : ∀ v : Bool, ∀ pol : CenterPolicy,
    classifyTrend (mkFinished pol (market v) 9 17 (by cases v <;> decide)) = none := by
  intro v pol; cases v <;> cases pol <;> decide +kernel
#print axioms greedyMiddleKinds
end R2.Atomize.Cases

namespace R2.Atomize.Cases
open Chan.Defs ChanLab.Signal
theorem allEnds : ∀ v : Bool,
    refinedEnds .maxExt (market v) 0 (row v) = [9,14,17,26] ∧
    refinedEnds .minSeed (market v) 0 (row v) = [3,6,9,12,17,20,23,26] := by decide +kernel
#print axioms allEnds
end R2.Atomize.Cases
