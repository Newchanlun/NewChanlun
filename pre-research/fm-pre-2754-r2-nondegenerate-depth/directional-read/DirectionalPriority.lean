import DirectionalBooks
namespace R2.Directional
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level ChanLab.Signal R2.Interval
variable {P : Type _} [LinearOrder P] {xs : List (Seg P)}

/-- 直接以未截段列上“是否有任一本同净向合法账”解释首选失败。 -/
theorem noMatch_iff (a b : Nat) (bound : b ≤ xs.length) :
    sameTrend (xs.take b) a b = none ↔
    ¬∃ (k : TrendKind) (f : Finished xs), target xs a b=some k ∧ f.first=a ∧ f.stop=b ∧ classifyTrend f=some k := by
  unfold sameTrend; rw [target_clip _ _ _ bound]
  cases t : target xs a b with
  | none => simp
  | some k =>
    simp only [Option.bind_some,Option.some.injEq]
    constructor
    · rintro miss ⟨l,f,rfl,ha,hb,hk⟩
      have h := (clipped_search_iff xs a b bound k).mpr ⟨f,ha,hb,hk⟩
      simp [miss] at h
    · intro h
      cases e : search (xs.take b) a b k with
      | none => rfl
      | some g =>
        obtain ⟨f,ha,hb,hk⟩ := (clipped_search_iff xs a b bound k).mp (by simp [e])
        exact False.elim (h ⟨k,f,rfl,ha,hb,hk⟩)

/-- 全行情上无同向趋势账但存在盘整账时，直接保留旧两端，不触发补切。 -/
theorem whole_consolidation (pol : CenterPolicy) {a b : Nat} (f : Finished xs)
    (fa : f.first=a) (fb : f.stop=b) (fk : classifyTrend f=some .consolidation)
    (noTrend : ¬∃ (k : TrendKind) (g : Finished xs), target xs a b=some k ∧ g.first=a ∧ g.stop=b ∧ classifyTrend g=some k) :
    ∃ g : Finished (xs.take b), readBlock pol xs a b = some ⟨.oneCenter,[g]⟩ ∧
      g.first=a ∧ g.stop=b ∧ classifyTrend g=some .consolidation := by
  have hl : b ≤ xs.length := fb ▸ f.bounded.2
  have v : a < b ∧ b ≤ (xs.take b).length := ⟨fa ▸ fb ▸ f.bounded.1,by simp [List.length_take,hl]⟩
  have nope := (noMatch_iff a b hl).2 noTrend
  have full := (clipped_search_iff xs a b hl .consolidation).2 ⟨f,fa,fb,fk⟩
  obtain ⟨g,eq⟩ := Option.isSome_iff_exists.mp full
  exact ⟨g,by simp [readBlock,choose,v,nope,eq,hl],search_sound eq⟩
#print axioms noMatch_iff
#print axioms whole_consolidation
end R2.Directional
