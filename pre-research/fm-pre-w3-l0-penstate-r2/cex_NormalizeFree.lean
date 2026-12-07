import Chan.Defs.Base.Kline
namespace R2
open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
variable {P : Type _} [LinearOrder P]
private def aligns (d : Dir) (p a : MergedBar P) : Prop :=
  match d with
  | .up => p.range.strictUp a.range
  | .down => a.range.strictUp p.range
private theorem freeOfAlign {d : Dir} {p a : MergedBar P} (h : aligns d p a) :
    ¬ hasInclusion p.range a.range := by
  cases d <;> simp only [aligns, Bar.strictUp, hasInclusion, Bar.contains] at * <;> grind
private theorem persist (d : Dir) (p a b : MergedBar P) (h : aligns d p a) :
    aligns d p (mergePair d a b) := by
  cases d with
  | up => exact ⟨lt_of_lt_of_le h.1 (le_max_left _ _), lt_of_lt_of_le h.2 (le_max_left _ _)⟩
  | down => exact ⟨lt_of_le_of_lt (min_le_left _ _) h.1, lt_of_le_of_lt (min_le_left _ _) h.2⟩
private theorem turn (p a : MergedBar P) (h : ¬ hasInclusion p.range a.range) :
    aligns (if p.range.hi < a.range.hi then .up else .down) p a := by
  split <;> simp only [aligns, Bar.strictUp, hasInclusion, Bar.contains] at * <;> grind
private theorem loopFree (rem : List (Bar P)) (i : Nat) (d : Dir) (doneRev : List (MergedBar P))
    (a : MergedBar P)
    (hd : doneRev.IsChain (fun x y => ¬ hasInclusion y.range x.range))
    (ha : ∀ p ∈ doneRev.head?, aligns d p a) :
    IsInclusionFree (klineNormalize.loop i d doneRev a rem) := by
  induction rem generalizing i d doneRev a with
  | nil =>
    exact List.isChain_reverse.mpr (List.isChain_cons.mpr ⟨fun p hp => freeOfAlign (ha p hp),hd⟩)
  | cons b bs ih =>
    simp only [klineNormalize.loop]
    split
    · apply ih _ _ _ _ hd
      exact fun p hp => persist d p a _ (ha p hp)
    · rename_i hn
      apply ih
      · exact List.isChain_cons.mpr ⟨fun p hp => freeOfAlign (ha p hp),hd⟩
      · by_cases hu : a.range.hi < b.hi <;> simpa [MergedBar.singleton, hu] using turn a (.singleton b i) hn
theorem normalized_free (policy : InitIncludePolicy) (raw : List (Bar P)) :
    IsInclusionFree (klineNormalize policy raw) := by
  cases raw with
  | nil => exact .nil
  | cons x xs => exact loopFree xs 1 policy.initial [] _ .nil (by simp)
#check normalized_free
end R2
