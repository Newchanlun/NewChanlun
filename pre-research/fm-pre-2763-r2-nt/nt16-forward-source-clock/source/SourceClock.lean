import ClockWitness

namespace SourceClock
open Chan.Defs.Alt Chan.Defs.Limits Reversal Forward IndependentNT16

/-- 用已封摆的界读结构，用原报价时标读价格；连接两者的是相邻摆共有的来源及端价。 -/
def AtSource (price : ℚ) (s : AltSeq ℚ) (m t : Nat) : Prop :=
  ∃ b, TurnAt s m b ∧ AtQuote s b t price

theorem sourcedCriterion (qs : List ℚ) (last : ℚ) (t : Fin (qs ++ [last]).length) :
    Safe (fun x m i => ∃ n ≥ qs.length + 1,
      AtSource ((qs ++ [last])[t.val]) (extract (prefixOf x n)) m i)
      (fun _ => True) (qs ++ [last]) t.val ↔
      (∃ m, AtSource ((qs ++ [last])[t.val]) (extract (qs ++ [last])) m t.val) ∧
        SeenHigher (qs ++ [last]) t :=
  twoClockCriterion qs last t (AtSource ((qs ++ [last])[t.val]))

#print axioms sourcedCriterion
end SourceClock
