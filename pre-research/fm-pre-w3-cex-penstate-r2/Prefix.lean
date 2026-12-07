import Chan.Defs.Base.Kline
namespace R2
open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
variable {P : Type _} [LinearOrder P]
private theorem loopPrefix (xs : List (Bar P)) (i : Nat) (d : Dir) (ds : List (MergedBar P)) (a : MergedBar P) :
    let goal := (klineNormalize.loop i d ds a xs).dropLast
    goal = ds.reverse ∨ ∃ pre post, xs = pre ++ post ∧ klineNormalize.loop i d ds a pre = goal := by
  induction xs generalizing i d ds a with
  | nil => simp [klineNormalize.loop]
  | cons b bs ih =>
    dsimp only
    by_cases h : hasInclusion a.range b
    · simp only [klineNormalize.loop, if_pos h]
      rcases ih (i+1) d ds (mergePair d a (.singleton b i)) with h0 | ⟨pre,post,h1,h2⟩
      · exact Or.inl h0
      · exact Or.inr ⟨b::pre,post,by simp [h1],by simpa only [klineNormalize.loop,if_pos h] using h2⟩
    · simp only [klineNormalize.loop, if_neg h]
      rcases ih (i+1) (if a.range.hi < b.hi then .up else .down) (a::ds) (.singleton b i) with h0 | ⟨pre,post,h1,h2⟩
      · exact Or.inr ⟨[],b::bs,rfl,by simpa only [klineNormalize.loop] using h0.symm⟩
      · exact Or.inr ⟨b::pre,post,by simp [h1],by simpa only [klineNormalize.loop,if_neg h] using h2⟩

theorem normalized_dropLast_prefix (p : InitIncludePolicy) (raw : List (Bar P)) :
    ∃ pre post, raw = pre ++ post ∧ klineNormalize p pre = (klineNormalize p raw).dropLast := by
  cases raw with
  | nil => exact ⟨[],[],rfl,rfl⟩
  | cons x xs =>
    rcases loopPrefix xs 1 p.initial [] (.singleton x 0) with h | ⟨pre,post,h1,h2⟩
    · exact ⟨[],x::xs,rfl,h.symm⟩
    · exact ⟨x::pre,post,by simp [h1],h2⟩
end R2
