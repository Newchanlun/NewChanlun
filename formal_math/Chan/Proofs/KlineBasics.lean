module

public import Chan.Defs.Base.Kline
import Chan.Proofs.OrderIntervals
import Chan.Proofs.SymmetryBasics

namespace Chan.Proofs.KlineBasics

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path

variable {P Q : Type _} [LinearOrder P] [LinearOrder Q]

@[expose] public section

/-! ## 辅助定义 -/

/-- 合并 K 线在严格换价下的像：只换值域，来源跨度与极值下标不变。 -/
def mapMergedBar (f : OrderEmb P Q) (b : MergedBar P) : MergedBar Q :=
  ⟨mapBarEmb f b.range, b.source, b.lowAt, b.highAt⟩

/-- 从规范化输出读出下一次包含合并要用的方向：输出不足两项时取初始方向，
否则比较末两项的高点。 -/
def lastDir (policy : InitIncludePolicy) (out : List (MergedBar P)) : Dir :=
  match out.reverse with
  | a :: prev :: _ => if prev.range.hi < a.range.hi then .up else .down
  | _ => policy.initial

end

/-! ## 私有辅助定义与引理 -/

private def normAligns (d : Dir) (p a : MergedBar P) : Prop :=
  match d with
  | .up => p.range.strictUp a.range
  | .down => a.range.strictUp p.range

private theorem normFreeOfAlign {d : Dir} {p a : MergedBar P} (h : normAligns d p a) :
    ¬ hasInclusion p.range a.range := by
  cases d with
  | up =>
    have hnc := Chan.Proofs.OrderIntervals.strictUp_not_contains h
    exact fun hc => hc.elim hnc.1 hnc.2.1
  | down =>
    have hnc := Chan.Proofs.OrderIntervals.strictUp_not_contains h
    exact fun hc => hc.elim hnc.2.1 hnc.1

private theorem normPersist (d : Dir) (p a b : MergedBar P) (h : normAligns d p a) :
    normAligns d p (mergePair d a b) := by
  cases d with
  | up => exact ⟨lt_of_lt_of_le h.1 (le_max_left _ _), lt_of_lt_of_le h.2 (le_max_left _ _)⟩
  | down => exact ⟨lt_of_le_of_lt (min_le_left _ _) h.1, lt_of_le_of_lt (min_le_left _ _) h.2⟩

private theorem normTurn (p a : MergedBar P) (h : ¬ hasInclusion p.range a.range) :
    normAligns (if p.range.hi < a.range.hi then .up else .down) p a := by
  rcases Chan.Proofs.OrderIntervals.contains_or_strict p.range a.range with
    hc | hc | hu | hd
  · exact absurd (Or.inl hc) h
  · exact absurd (Or.inr hc) h
  · simp only [normAligns, hu.2, ↓reduceIte]
    exact hu
  · have hnot : ¬ p.range.hi < a.range.hi := not_lt_of_gt hd.2
    simp [normAligns, hnot, Bar.strictDown] at *
    exact hd

private theorem normLoopFree (rem : List (Bar P)) (i : Nat) (d : Dir)
    (doneRev : List (MergedBar P)) (a : MergedBar P)
    (hd : doneRev.IsChain (fun x y => ¬ hasInclusion y.range x.range))
    (ha : ∀ p ∈ doneRev.head?, normAligns d p a) :
    IsInclusionFree (klineNormalize.loop i d doneRev a rem) := by
  induction rem generalizing i d doneRev a with
  | nil =>
    exact List.isChain_reverse.mpr
      (List.isChain_cons.mpr ⟨fun p hp => normFreeOfAlign (ha p hp), hd⟩)
  | cons b bs ih =>
    simp only [klineNormalize.loop]
    split
    · apply ih _ _ _ _ hd
      exact fun p hp => normPersist d p a _ (ha p hp)
    · rename_i hn
      apply ih
      · exact List.isChain_cons.mpr ⟨fun p hp => normFreeOfAlign (ha p hp), hd⟩
      · by_cases hu : a.range.hi < b.hi <;>
          simpa [MergedBar.singleton, hu] using normTurn a (.singleton b i) hn

private def loopState (i : Nat) (dir : Dir) (doneRev : List (MergedBar P)) (a : MergedBar P) :
    List (Bar P) → Nat × Dir × List (MergedBar P) × MergedBar P
  | [] => (i, dir, doneRev, a)
  | b :: bs =>
    let next := MergedBar.singleton b i
    if hasInclusion a.range b then
      loopState (i + 1) dir doneRev (mergePair dir a next) bs
    else
      loopState (i + 1) (if a.range.hi < b.hi then .up else .down) (a :: doneRev) next bs

private theorem loop_eq_loopState (i : Nat) (dir : Dir) (doneRev : List (MergedBar P))
    (a : MergedBar P) (xs : List (Bar P)) :
    klineNormalize.loop i dir doneRev a xs =
      let st := loopState i dir doneRev a xs
      (st.2.2.2 :: st.2.2.1).reverse := by
  induction xs generalizing i dir doneRev a with
  | nil => rfl
  | cons b bs ih =>
    simp only [klineNormalize.loop, loopState]
    split <;> exact ih _ _ _ _

private theorem loopState_append (i : Nat) (dir : Dir) (doneRev : List (MergedBar P))
    (a : MergedBar P) (xs ys : List (Bar P)) :
    loopState i dir doneRev a (xs ++ ys) =
      let st := loopState i dir doneRev a xs
      loopState st.1 st.2.1 st.2.2.1 st.2.2.2 ys := by
  induction xs generalizing i dir doneRev a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, loopState]
    split <;> exact ih _ _ _ _

private theorem loop_append (i : Nat) (dir : Dir) (doneRev : List (MergedBar P))
    (a : MergedBar P) (xs ys : List (Bar P)) :
    klineNormalize.loop i dir doneRev a (xs ++ ys) =
      let st := loopState i dir doneRev a xs
      klineNormalize.loop st.1 st.2.1 st.2.2.1 st.2.2.2 ys := by
  rw [loop_eq_loopState, loopState_append, ← loop_eq_loopState]

private theorem loopState_fst (i : Nat) (dir : Dir) (doneRev : List (MergedBar P))
    (a : MergedBar P) (xs : List (Bar P)) :
    (loopState i dir doneRev a xs).1 = i + xs.length := by
  induction xs generalizing i dir doneRev a with
  | nil => simp [loopState]
  | cons b bs ih =>
    simp only [loopState, List.length_cons]
    split <;> rw [ih] <;> omega

private def dirInv (policy : InitIncludePolicy) (dir : Dir)
    (doneRev : List (MergedBar P)) (a : MergedBar P) : Prop :=
  match doneRev with
  | [] => dir = policy.initial
  | prev :: _ => normAligns dir prev a

private theorem lastDir_of_dirInv (policy : InitIncludePolicy) (dir : Dir)
    (doneRev : List (MergedBar P)) (a : MergedBar P)
    (h : dirInv policy dir doneRev a) :
    lastDir policy (a :: doneRev).reverse = dir := by
  cases doneRev with
  | nil =>
    simp [lastDir, dirInv] at h ⊢
    exact h.symm
  | cons prev rest =>
    simp only [lastDir, List.reverse_reverse]
    cases dir with
    | up =>
      simp only [dirInv, normAligns] at h
      simp [h.2]
    | down =>
      simp only [dirInv, normAligns] at h
      have hnot : ¬ prev.range.hi < a.range.hi := not_lt_of_gt h.2
      simp [hnot]

private theorem loopState_dirInv (policy : InitIncludePolicy) (i : Nat) (dir : Dir)
    (doneRev : List (MergedBar P)) (a : MergedBar P) (xs : List (Bar P))
    (h : dirInv policy dir doneRev a) :
    let st := loopState i dir doneRev a xs
    dirInv policy st.2.1 st.2.2.1 st.2.2.2 := by
  induction xs generalizing i dir doneRev a with
  | nil => exact h
  | cons b bs ih =>
    simp only [loopState]
    split
    · apply ih
      cases doneRev with
      | nil => exact h
      | cons prev rest => exact normPersist dir prev a _ h
    · rename_i hn
      apply ih
      by_cases hu : a.range.hi < b.hi <;>
        simpa [dirInv, MergedBar.singleton, hu] using normTurn a (.singleton b i) hn

private theorem mergePair_source_eq (d : Dir) (a : MergedBar P) (b : Bar P) (i : Nat)
    (h : a.source.last < i) :
    (mergePair d a (.singleton b i)).source.first = a.source.first ∧
      (mergePair d a (.singleton b i)).source.last = i := by
  have hlt : a.source.first < i := lt_of_le_of_lt a.source.ordered h
  cases d <;> simp [mergePair, MergedBar.singleton, Span.join,
    Nat.min_eq_left hlt.le, Nat.max_eq_right h.le]

private theorem loop_of_inclusionFree (k : Nat) (dir : Dir) (doneRev : List (MergedBar P))
    (x : Bar P) (xs : List (Bar P))
    (h : (x :: xs).IsChain (fun a b => ¬ hasInclusion a b)) :
    klineNormalize.loop (k + 1) dir doneRev (MergedBar.singleton x k) xs =
      doneRev.reverse ++ ((x :: xs).zipIdx k).map (fun p => MergedBar.singleton p.1 p.2) := by
  induction xs generalizing k dir doneRev x with
  | nil => simp [klineNormalize.loop]
  | cons y ys ih =>
    obtain ⟨hxy, htail⟩ := List.isChain_cons_cons.mp h
    have hxy' : ¬ hasInclusion (MergedBar.singleton x k).range y := hxy
    simp only [klineNormalize.loop, hxy', ↓reduceIte]
    rw [ih (k + 1) _ (MergedBar.singleton x k :: doneRev) y htail]
    simp [List.zipIdx_cons, List.append_assoc]

private theorem map_range_singleton_zipIdx (xs : List (Bar P)) (k : Nat) :
    ((xs.zipIdx k).map (fun p => MergedBar.singleton p.1 p.2)).map (·.range) = xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.map_cons, ih]
    rfl

private theorem loop_length_le (i : Nat) (dir : Dir) (doneRev : List (MergedBar P))
    (a : MergedBar P) (xs : List (Bar P)) :
    (klineNormalize.loop i dir doneRev a xs).length ≤ doneRev.length + 1 + xs.length := by
  induction xs generalizing i dir doneRev a with
  | nil => simp [klineNormalize.loop]
  | cons b bs ih =>
    simp only [klineNormalize.loop, List.length_cons]
    split
    · exact Nat.le_trans (ih _ _ _ _) (by omega)
    · have h := ih (i + 1) (if a.range.hi < b.hi then .up else .down) (a :: doneRev) (.singleton b i)
      simp only [List.length_cons] at h
      omega

private theorem loop_length_ge (i : Nat) (dir : Dir) (doneRev : List (MergedBar P))
    (a : MergedBar P) (xs : List (Bar P)) :
    doneRev.length + 1 ≤ (klineNormalize.loop i dir doneRev a xs).length := by
  induction xs generalizing i dir doneRev a with
  | nil => simp [klineNormalize.loop]
  | cons b bs ih =>
    simp only [klineNormalize.loop]
    split
    · exact ih _ _ _ _
    · have h := ih (i + 1) (if a.range.hi < b.hi then .up else .down) (a :: doneRev) (.singleton b i)
      simp only [List.length_cons] at h
      omega

private theorem loop_length_eq_imp_chain (i : Nat) (dir : Dir) (doneRev : List (MergedBar P))
    (a : MergedBar P) (xs : List (Bar P))
    (h : (klineNormalize.loop i dir doneRev a xs).length = doneRev.length + 1 + xs.length) :
    (a.range :: xs).IsChain (fun u v => ¬ hasInclusion u v) := by
  induction xs generalizing i dir doneRev a with
  | nil => exact List.isChain_singleton _
  | cons b bs ih =>
    simp only [klineNormalize.loop, List.length_cons] at h
    split at h
    · have hle := loop_length_le (i + 1) dir doneRev (mergePair dir a (.singleton b i)) bs
      omega
    · rename_i hni
      have hlen : (klineNormalize.loop (i + 1) (if a.range.hi < b.hi then .up else .down)
          (a :: doneRev) (.singleton b i) bs).length = (a :: doneRev).length + 1 + bs.length := by
        simp only [List.length_cons]
        omega
      exact List.isChain_cons_cons.mpr ⟨hni, ih _ _ _ _ hlen⟩

private theorem loop_rawCount_sum (i : Nat) (dir : Dir) (doneRev : List (MergedBar P))
    (a : MergedBar P) (xs : List (Bar P)) (hi : a.source.last + 1 = i) :
    ((klineNormalize.loop i dir doneRev a xs).map MergedBar.rawCount).sum =
      (doneRev.map MergedBar.rawCount).sum + a.rawCount + xs.length := by
  induction xs generalizing i dir doneRev a with
  | nil =>
    simp [klineNormalize.loop, List.map_reverse, List.sum_reverse]
  | cons b bs ih =>
    simp only [klineNormalize.loop, List.length_cons]
    split
    · obtain ⟨hf, hl⟩ := mergePair_source_eq dir a b i (by omega)
      have hord := a.source.ordered
      have hrc : (mergePair dir a (.singleton b i)).rawCount = a.rawCount + 1 := by
        simp only [MergedBar.rawCount, hf, hl]
        omega
      rw [ih (i + 1) dir doneRev (mergePair dir a (.singleton b i)) (by omega), hrc]
      omega
    · rw [ih (i + 1) _ (a :: doneRev) (.singleton b i) rfl]
      simp [MergedBar.rawCount, MergedBar.singleton]
      omega

private theorem loop_source_chain (i : Nat) (dir : Dir) (doneRev : List (MergedBar P))
    (a : MergedBar P) (xs : List (Bar P)) (hi : a.source.last + 1 = i)
    (hc : (a :: doneRev).IsChain (fun x y => y.source.last + 1 = x.source.first)) :
    (klineNormalize.loop i dir doneRev a xs).IsChain
      (fun x y => x.source.last + 1 = y.source.first) := by
  induction xs generalizing i dir doneRev a with
  | nil =>
    exact List.isChain_reverse.mpr hc
  | cons b bs ih =>
    simp only [klineNormalize.loop]
    split
    · obtain ⟨hf, hl⟩ := mergePair_source_eq dir a b i (by omega)
      apply ih (i + 1) dir doneRev (mergePair dir a (.singleton b i)) (by omega)
      exact List.isChain_cons.mpr
        ⟨fun x hx => ((List.isChain_cons.mp hc).1 x hx).trans hf.symm, (List.isChain_cons.mp hc).2⟩
    · exact ih (i + 1) _ (a :: doneRev) (.singleton b i) rfl
        (List.isChain_cons_cons.mpr ⟨hi, hc⟩)

private theorem loop_head_source (i : Nat) (dir : Dir) (doneRev : List (MergedBar P))
    (a : MergedBar P) (xs : List (Bar P)) (hi : a.source.last + 1 = i)
    (h0 : ∀ h, (a :: doneRev).reverse.head? = some h → h.source.first = 0) :
    ∀ h, (klineNormalize.loop i dir doneRev a xs).head? = some h → h.source.first = 0 := by
  induction xs generalizing i dir doneRev a with
  | nil =>
    simpa [klineNormalize.loop] using h0
  | cons b bs ih =>
    simp only [klineNormalize.loop]
    split
    · obtain ⟨hf, hl⟩ := mergePair_source_eq dir a b i (by omega)
      apply ih (i + 1) dir doneRev (mergePair dir a (.singleton b i)) (by omega)
      intro h hh
      cases doneRev with
      | nil =>
        simp only [List.reverse_singleton, List.head?_cons, Option.some.injEq] at hh
        rw [← hh, hf]
        exact h0 a (by simp)
      | cons d ds =>
        have hne : (d :: ds).reverse ≠ [] := by simp
        rw [List.reverse_cons, List.head?_append_of_ne_nil _ hne] at hh
        exact h0 h (by rwa [List.reverse_cons, List.head?_append_of_ne_nil _ hne])
    · apply ih (i + 1) _ (a :: doneRev) (.singleton b i) rfl
      intro h hh
      have hne : (a :: doneRev).reverse ≠ [] := by simp
      rw [List.reverse_cons, List.head?_append_of_ne_nil _ hne] at hh
      exact h0 h hh

private theorem loopState_last_source (i : Nat) (dir : Dir) (doneRev : List (MergedBar P))
    (a : MergedBar P) (xs : List (Bar P)) (hi : a.source.last + 1 = i) :
    (loopState i dir doneRev a xs).2.2.2.source.last + 1 = i + xs.length := by
  induction xs generalizing i dir doneRev a with
  | nil => simpa [loopState] using hi
  | cons b bs ih =>
    simp only [loopState, List.length_cons]
    split
    · obtain ⟨_, hl⟩ := mergePair_source_eq dir a b i (by omega)
      rw [ih (i + 1) dir doneRev (mergePair dir a (.singleton b i)) (by omega)]
      omega
    · rw [ih (i + 1) _ (a :: doneRev) (.singleton b i) rfl]
      omega

private def barValid (orig : List (Bar P)) (m : MergedBar P) : Prop :=
  m.source.first ≤ m.lowAt ∧ m.lowAt ≤ m.source.last ∧
  (∃ b, orig[m.lowAt]? = some b ∧ b.lo = m.range.lo) ∧
  m.source.first ≤ m.highAt ∧ m.highAt ≤ m.source.last ∧
  (∃ b, orig[m.highAt]? = some b ∧ b.hi = m.range.hi)

private theorem barValid_singleton (orig : List (Bar P)) (i : Nat) (b : Bar P)
    (hb : orig[i]? = some b) :
    barValid orig (MergedBar.singleton b i) := by
  refine ⟨Nat.le_refl _, Nat.le_refl _, ⟨b, hb, rfl⟩, Nat.le_refl _, Nat.le_refl _, ⟨b, hb, rfl⟩⟩

private theorem barValid_mergePair (orig : List (Bar P)) (d : Dir) (a : MergedBar P)
    (b : Bar P) (i : Nat) (ha : barValid orig a) (hb : orig[i]? = some b)
    (hord : a.source.last < i) :
    barValid orig (mergePair d a (.singleton b i)) := by
  obtain ⟨hf, hl⟩ := mergePair_source_eq d a b i hord
  obtain ⟨hlo1, hlo2, ⟨blo, hblo1, hblo2⟩, hhi1, hhi2, ⟨bhi, hbhi1, hbhi2⟩⟩ := ha
  have hfi : a.source.first ≤ i := Nat.le_trans a.source.ordered (Nat.le_of_lt hord)
  cases d with
  | up =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hf]; dsimp only [mergePair, MergedBar.singleton]
      split <;> [exact hfi; exact hlo1]
    · rw [hl]; dsimp only [mergePair, MergedBar.singleton]
      split <;> [exact Nat.le_refl _; exact Nat.le_trans hlo2 (Nat.le_of_lt hord)]
    · dsimp only [mergePair, MergedBar.singleton]
      split
      · rename_i hlt
        exact ⟨b, hb, (max_eq_right hlt.le).symm⟩
      · rename_i hge
        exact ⟨blo, hblo1, hblo2.trans (max_eq_left (le_of_not_gt hge)).symm⟩
    · rw [hf]; dsimp only [mergePair, MergedBar.singleton]
      split <;> [exact hfi; exact hhi1]
    · rw [hl]; dsimp only [mergePair, MergedBar.singleton]
      split <;> [exact Nat.le_refl _; exact Nat.le_trans hhi2 (Nat.le_of_lt hord)]
    · dsimp only [mergePair, MergedBar.singleton]
      split
      · rename_i hlt
        exact ⟨b, hb, (max_eq_right hlt.le).symm⟩
      · rename_i hge
        exact ⟨bhi, hbhi1, hbhi2.trans (max_eq_left (le_of_not_gt hge)).symm⟩
  | down =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hf]; dsimp only [mergePair, MergedBar.singleton]
      split <;> [exact hfi; exact hlo1]
    · rw [hl]; dsimp only [mergePair, MergedBar.singleton]
      split <;> [exact Nat.le_refl _; exact Nat.le_trans hlo2 (Nat.le_of_lt hord)]
    · dsimp only [mergePair, MergedBar.singleton]
      split
      · rename_i hlt
        exact ⟨b, hb, (min_eq_right hlt.le).symm⟩
      · rename_i hge
        exact ⟨blo, hblo1, hblo2.trans (min_eq_left (le_of_not_gt hge)).symm⟩
    · rw [hf]; dsimp only [mergePair, MergedBar.singleton]
      split <;> [exact hfi; exact hhi1]
    · rw [hl]; dsimp only [mergePair, MergedBar.singleton]
      split <;> [exact Nat.le_refl _; exact Nat.le_trans hhi2 (Nat.le_of_lt hord)]
    · dsimp only [mergePair, MergedBar.singleton]
      split
      · rename_i hlt
        exact ⟨b, hb, (min_eq_right hlt.le).symm⟩
      · rename_i hge
        exact ⟨bhi, hbhi1, hbhi2.trans (min_eq_left (le_of_not_gt hge)).symm⟩

private theorem loop_barValid (orig : List (Bar P)) (i : Nat) (dir : Dir)
    (doneRev : List (MergedBar P)) (a : MergedBar P) (rem : List (Bar P))
    (ha : barValid orig a) (hd : ∀ m ∈ doneRev, barValid orig m)
    (hi : a.source.last + 1 = i)
    (hrem : ∀ k b, rem[k]? = some b → orig[i + k]? = some b) :
    ∀ m ∈ klineNormalize.loop i dir doneRev a rem, barValid orig m := by
  induction rem generalizing i dir doneRev a with
  | nil =>
    intro m hm
    simp only [klineNormalize.loop, List.mem_reverse, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact ha
    · exact hd m hm
  | cons b bs ih =>
    have hb : orig[i]? = some b := by simpa using hrem 0 b rfl
    have hrem' : ∀ k c, bs[k]? = some c → orig[(i + 1) + k]? = some c := by
      intro k c hc
      have := hrem (k + 1) c (by simpa using hc)
      rwa [show i + (k + 1) = (i + 1) + k by omega] at this
    simp only [klineNormalize.loop]
    split
    · obtain ⟨_, hl⟩ := mergePair_source_eq dir a b i (by omega)
      exact ih (i + 1) dir doneRev (mergePair dir a (.singleton b i))
        (barValid_mergePair orig dir a b i ha hb (by omega)) hd (by omega) hrem'
    · refine ih (i + 1) _ (a :: doneRev) (.singleton b i)
        (barValid_singleton orig i b hb) ?_ rfl hrem'
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ha
      · exact hd m hm

private theorem loop_doneRev_prefix (i : Nat) (dir : Dir) (doneRev : List (MergedBar P))
    (a : MergedBar P) (ys : List (Bar P)) :
    doneRev.reverse <+: klineNormalize.loop i dir doneRev a ys := by
  induction ys generalizing i dir doneRev a with
  | nil =>
    simp [klineNormalize.loop]
  | cons b bs ih =>
    simp only [klineNormalize.loop]
    split
    · exact ih _ _ _ _
    · have h1 : doneRev.reverse <+: (a :: doneRev).reverse := by
        simp [List.reverse_cons]
      exact h1.trans (ih _ _ _ _)

private theorem loop_at_doneRev_length (i : Nat) (dir : Dir) (doneRev : List (MergedBar P))
    (a : MergedBar P) (ys : List (Bar P)) (hi : a.source.last + 1 = i) :
    ∃ a', (klineNormalize.loop i dir doneRev a ys)[doneRev.length]? = some a' ∧
      a'.source.first = a.source.first ∧ a.source.last ≤ a'.source.last := by
  induction ys generalizing i dir doneRev a with
  | nil =>
    refine ⟨a, ?_, rfl, Nat.le_refl _⟩
    simp [klineNormalize.loop]
  | cons b bs ih =>
    simp only [klineNormalize.loop]
    split
    · obtain ⟨hf, hl⟩ := mergePair_source_eq dir a b i (by omega)
      obtain ⟨a', hget, hfirst, hlast⟩ :=
        ih (i + 1) dir doneRev (mergePair dir a (.singleton b i)) (by omega)
      exact ⟨a', hget, hfirst.trans hf, Nat.le_trans (by omega) hlast⟩
    · refine ⟨a, ?_, rfl, Nat.le_refl _⟩
      obtain ⟨t, ht⟩ := loop_doneRev_prefix (i + 1)
        (if a.range.hi < b.hi then .up else .down) (a :: doneRev) (.singleton b i) bs
      rw [← ht]
      simp [List.reverse_cons, List.append_assoc]

private theorem mergePair_mapEmb_aux (f : OrderEmb P Q) (d : Dir) (a b : MergedBar P) :
    mergePair d (mapMergedBar f a) (mapMergedBar f b) = mapMergedBar f (mergePair d a b) := by
  have hsm : StrictMono f.apply := Chan.Proofs.SymmetryBasics.emb_strictMono f
  have hmono : Monotone f.apply := hsm.monotone
  cases d with
  | up =>
    simp only [mergePair, mapMergedBar, mapBarEmb, hmono.map_max, hsm.lt_iff_lt]
  | down =>
    simp only [mergePair, mapMergedBar, mapBarEmb, hmono.map_min, hsm.lt_iff_lt]

private theorem loop_mapEmb (f : OrderEmb P Q) (i : Nat) (dir : Dir)
    (doneRev : List (MergedBar P)) (a : MergedBar P) (xs : List (Bar P)) :
    klineNormalize.loop i dir (doneRev.map (mapMergedBar f)) (mapMergedBar f a)
        (xs.map (mapBarEmb f)) =
      (klineNormalize.loop i dir doneRev a xs).map (mapMergedBar f) := by
  induction xs generalizing i dir doneRev a with
  | nil =>
    simp [klineNormalize.loop, List.map_reverse]
  | cons b bs ih =>
    have hsm : StrictMono f.apply := Chan.Proofs.SymmetryBasics.emb_strictMono f
    have hinc : hasInclusion (mapMergedBar f a).range (mapBarEmb f b) ↔ hasInclusion a.range b := by
      simp only [mapMergedBar, hasInclusion, Chan.Proofs.SymmetryBasics.mapBarEmb_contains]
    have hlt : (mapMergedBar f a).range.hi < (mapBarEmb f b).hi ↔ a.range.hi < b.hi :=
      hsm.lt_iff_lt
    have hmp : mergePair dir (mapMergedBar f a) (MergedBar.singleton (mapBarEmb f b) i) =
        mapMergedBar f (mergePair dir a (MergedBar.singleton b i)) :=
      mergePair_mapEmb_aux f dir a (MergedBar.singleton b i)
    simp only [List.map_cons, klineNormalize.loop]
    by_cases hc : hasInclusion a.range b
    · have hc' : hasInclusion (mapMergedBar f a).range (mapBarEmb f b) := hinc.mpr hc
      simp only [hc, hc', ↓reduceIte, hmp]
      exact ih (i + 1) dir doneRev (mergePair dir a (.singleton b i))
    · have hc' : ¬ hasInclusion (mapMergedBar f a).range (mapBarEmb f b) := mt hinc.mp hc
      simp only [hc, hc', ↓reduceIte, hlt]
      exact ih (i + 1) (if a.range.hi < b.hi then .up else .down) (a :: doneRev) (.singleton b i)

public section

/-! ## 一、输出无包含 -/

/-- 对任意初始方向策略与输入列表，`klineNormalize policy xs` 满足 `IsInclusionFree`。 -/
theorem klineNormalize_inclusionFree (policy : InitIncludePolicy) (xs : List (Bar P)) :
    IsInclusionFree (klineNormalize policy xs) := by
  cases xs with
  | nil => exact .nil
  | cons x xs => exact normLoopFree xs 1 policy.initial [] (.singleton x 0) .nil (by simp)

/-- 对任意初始方向策略与输入列表，`klineNormalize policy xs` 中相邻两项的值域满足严格上升或严格下降。 -/
theorem klineNormalize_adjacent_strict (policy : InitIncludePolicy) (xs : List (Bar P)) :
    (klineNormalize policy xs).IsChain
      (fun a b => a.range.strictUp b.range ∨ a.range.strictDown b.range) :=
  (klineNormalize_inclusionFree policy xs).imp fun a b h => by
    rcases Chan.Proofs.OrderIntervals.contains_or_strict a.range b.range with hc | hc | hu | hd
    · exact absurd (Or.inl hc) h
    · exact absurd (Or.inr hc) h
    · exact Or.inl hu
    · exact Or.inr hd

/-- 对任意两个区间 `a`、`b`，互不包含等价于 `a` 严格上升到 `b` 或 `a` 严格下降到 `b`。 -/
theorem not_hasInclusion_iff_strict (a b : Bar P) :
    ¬ hasInclusion a b ↔ a.strictUp b ∨ a.strictDown b := by
  constructor
  · intro h
    rcases Chan.Proofs.OrderIntervals.contains_or_strict a b with hc | hc | hu | hd
    · exact absurd (Or.inl hc) h
    · exact absurd (Or.inr hc) h
    · exact Or.inl hu
    · exact Or.inr hd
  · rintro (hu | hd)
    · have hnc := Chan.Proofs.OrderIntervals.strictUp_not_contains hu
      exact fun hc => hc.elim hnc.1 hnc.2.1
    · have hnc := Chan.Proofs.OrderIntervals.strictUp_not_contains hd
      exact fun hc => hc.elim hnc.2.1 hnc.1

/-! ## 二、相邻无包含时逐根保留；取值域后再规范化，值域不变 -/

/-- 单根输入 `[x]` 经 `klineNormalize policy` 规范化为 `[MergedBar.singleton x 0]`。 -/
theorem klineNormalize_singleton (policy : InitIncludePolicy) (x : Bar P) :
    klineNormalize policy [x] = [MergedBar.singleton x 0] := rfl

/-- 若输入列表相邻两根互不包含，则 `klineNormalize policy xs` 等于逐项按原下标构造的 `MergedBar.singleton` 列表。 -/
theorem klineNormalize_of_inclusionFree (policy : InitIncludePolicy) (xs : List (Bar P))
    (h : xs.IsChain (fun a b => ¬ hasInclusion a b)) :
    klineNormalize policy xs = xs.zipIdx.map (fun p => MergedBar.singleton p.1 p.2) := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    simpa [klineNormalize] using loop_of_inclusionFree 0 policy.initial [] x rest h

/-- 对任意初始方向策略 `p`、`q` 与输入 `xs`，取出 `klineNormalize p xs` 的值域后再以 `q` 规范化并取值域，结果等于第一次规范化的值域列表。 -/
theorem klineNormalize_idempotent_range (p q : InitIncludePolicy) (xs : List (Bar P)) :
    (klineNormalize q ((klineNormalize p xs).map (·.range))).map (·.range) =
      (klineNormalize p xs).map (·.range) := by
  have hchain : ((klineNormalize p xs).map (·.range)).IsChain (fun a b => ¬ hasInclusion a b) := by
    simpa only [List.isChain_map] using klineNormalize_inclusionFree p xs
  rw [klineNormalize_of_inclusionFree q _ hchain]
  exact map_range_singleton_zipIdx ((klineNormalize p xs).map (·.range)) 0

/-- `klineNormalize policy xs` 的长度等于 `xs` 的长度，等价于 `xs` 中相邻两根互不包含。 -/
theorem klineNormalize_length_eq_iff (policy : InitIncludePolicy) (xs : List (Bar P)) :
    (klineNormalize policy xs).length = xs.length ↔
      xs.IsChain (fun a b => ¬ hasInclusion a b) := by
  constructor
  · intro h
    cases xs with
    | nil => exact .nil
    | cons x rest =>
      have hlen : (klineNormalize.loop 1 policy.initial [] (.singleton x 0) rest).length =
          ([] : List (MergedBar P)).length + 1 + rest.length := by
        simpa [klineNormalize, Nat.add_comm] using h
      simpa [MergedBar.singleton] using
        loop_length_eq_imp_chain 1 policy.initial [] (.singleton x 0) rest hlen
  · intro h
    rw [klineNormalize_of_inclusionFree policy xs h]
    simp

/-! ## 三、原始根数与来源跨度 -/

/-- `klineNormalize policy xs` 为空列表，等价于输入 `xs` 为空列表。 -/
theorem klineNormalize_eq_nil_iff (policy : InitIncludePolicy) (xs : List (Bar P)) :
    klineNormalize policy xs = [] ↔ xs = [] := by
  cases xs with
  | nil => simp [klineNormalize]
  | cons x rest =>
    constructor
    · intro h
      have hge := loop_length_ge 1 policy.initial [] (.singleton x 0) rest
      change klineNormalize.loop 1 policy.initial [] (.singleton x 0) rest = [] at h
      rw [h] at hge
      simp at hge
    · intro h
      cases h

/-- 规范化输出的长度不超过输入列表的长度。 -/
theorem klineNormalize_length_le (policy : InitIncludePolicy) (xs : List (Bar P)) :
    (klineNormalize policy xs).length ≤ xs.length := by
  cases xs with
  | nil => simp [klineNormalize]
  | cons x rest =>
    have h := loop_length_le 1 policy.initial [] (.singleton x 0) rest
    simpa [klineNormalize, Nat.add_comm] using h

/-- 规范化输出各项的 `rawCount` 之和等于输入列表的长度。 -/
theorem klineNormalize_rawCount_sum (policy : InitIncludePolicy) (xs : List (Bar P)) :
    ((klineNormalize policy xs).map MergedBar.rawCount).sum = xs.length := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    have h := loop_rawCount_sum 1 policy.initial [] (.singleton x 0) rest rfl
    simpa [klineNormalize, MergedBar.rawCount, MergedBar.singleton, Nat.add_comm] using h

/-- 规范化输出中相邻两项的来源跨度满足前项 `last + 1` 等于后项 `first`。 -/
theorem klineNormalize_source_chain (policy : InitIncludePolicy) (xs : List (Bar P)) :
    (klineNormalize policy xs).IsChain (fun a b => a.source.last + 1 = b.source.first) := by
  cases xs with
  | nil => exact .nil
  | cons x rest =>
    exact loop_source_chain 1 policy.initial [] (.singleton x 0) rest rfl (List.isChain_singleton _)

/-- 若 `klineNormalize policy xs` 的首项为 `some a`，则 `a.source.first = 0`。 -/
theorem klineNormalize_head_source (policy : InitIncludePolicy) (xs : List (Bar P))
    (a : MergedBar P) (h : (klineNormalize policy xs).head? = some a) : a.source.first = 0 := by
  cases xs with
  | nil => simp [klineNormalize] at h
  | cons x rest =>
    exact loop_head_source 1 policy.initial [] (.singleton x 0) rest rfl
      (fun b hb => by
        simp only [List.reverse_singleton, List.head?_cons, Option.some.injEq] at hb
        rw [← hb]
        rfl)
      a h

/-- 若 `klineNormalize policy xs` 的末项为 `some a`，则 `a.source.last + 1 = xs.length`。 -/
theorem klineNormalize_getLast_source (policy : InitIncludePolicy) (xs : List (Bar P))
    (a : MergedBar P) (h : (klineNormalize policy xs).getLast? = some a) :
    a.source.last + 1 = xs.length := by
  cases xs with
  | nil => simp [klineNormalize] at h
  | cons x rest =>
    simp only [klineNormalize, loop_eq_loopState] at h
    have heq : (loopState 1 policy.initial [] (.singleton x 0) rest).2.2.2 = a := by
      simpa using h
    have hlast := loopState_last_source 1 policy.initial [] (.singleton x 0) rest rfl
    rw [heq] at hlast
    simpa [Nat.add_comm] using hlast

/-! ## 四、极值下标如实 -/

/-- 对输出中的任一项 `m`，`m.lowAt` 落在 `m.source` 闭区间内，且原表该下标处的区间低点等于 `m.range.lo`。 -/
theorem klineNormalize_lowAt (policy : InitIncludePolicy) (xs : List (Bar P)) :
    ∀ m ∈ klineNormalize policy xs, m.source.first ≤ m.lowAt ∧ m.lowAt ≤ m.source.last ∧
      ∃ b, xs[m.lowAt]? = some b ∧ b.lo = m.range.lo := by
  cases xs with
  | nil => intro m hm; simp [klineNormalize] at hm
  | cons x rest =>
    intro m hm
    have hv := loop_barValid (x :: rest) 1 policy.initial [] (.singleton x 0) rest
      (barValid_singleton (x :: rest) 0 x rfl) (by simp) rfl
      (fun k b hb => by simpa [Nat.add_comm] using hb) m hm
    exact ⟨hv.1, hv.2.1, hv.2.2.1⟩

/-- 对输出中的任一项 `m`，`m.highAt` 落在 `m.source` 闭区间内，且原表该下标处的区间高点等于 `m.range.hi`。 -/
theorem klineNormalize_highAt (policy : InitIncludePolicy) (xs : List (Bar P)) :
    ∀ m ∈ klineNormalize policy xs, m.source.first ≤ m.highAt ∧ m.highAt ≤ m.source.last ∧
      ∃ b, xs[m.highAt]? = some b ∧ b.hi = m.range.hi := by
  cases xs with
  | nil => intro m hm; simp [klineNormalize] at hm
  | cons x rest =>
    intro m hm
    have hv := loop_barValid (x :: rest) 1 policy.initial [] (.singleton x 0) rest
      (barValid_singleton (x :: rest) 0 x rfl) (by simp) rfl
      (fun k b hb => by simpa [Nat.add_comm] using hb) m hm
    exact ⟨hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩

/-- 对输出中的任一项 `m`，其来源跨度内存在原始 K 线的低点不高于 `m.range.lo`，也存在原始 K 线的高点不低于 `m.range.hi`。 -/
theorem klineNormalize_range_within_raw_hull (policy : InitIncludePolicy) (xs : List (Bar P)) :
    ∀ m ∈ klineNormalize policy xs,
      (∃ i b, m.source.first ≤ i ∧ i ≤ m.source.last ∧ xs[i]? = some b ∧ b.lo ≤ m.range.lo) ∧
      (∃ i b, m.source.first ≤ i ∧ i ≤ m.source.last ∧ xs[i]? = some b ∧ m.range.hi ≤ b.hi) := by
  intro m hm
  obtain ⟨hlo1, hlo2, blo, hblo1, hblo2⟩ := klineNormalize_lowAt policy xs m hm
  obtain ⟨hhi1, hhi2, bhi, hbhi1, hbhi2⟩ := klineNormalize_highAt policy xs m hm
  exact ⟨⟨m.lowAt, blo, hlo1, hlo2, hblo1, le_of_eq hblo2⟩,
    ⟨m.highAt, bhi, hhi1, hhi2, hbhi1, le_of_eq hbhi2.symm⟩⟩

/-! ## 五、追加一根：给定初始方向策略，可从已有输出续算 -/

/-- 空列表追加单根 `b` 后规范化结果为 `[MergedBar.singleton b 0]`。 -/
theorem klineNormalize_snoc_nil (policy : InitIncludePolicy) (b : Bar P) :
    klineNormalize policy ([] ++ [b]) = [MergedBar.singleton b 0] := rfl

/-- 若 `klineNormalize policy xs` 的末项为 `some a` 且 `a.range` 与 `b` 存在包含关系，
则追加 `b` 后的规范化输出等于去掉末项再拼接按 `lastDir` 合并 `a` 与单根 `b` 的结果。 -/
theorem klineNormalize_snoc_of_inclusion (policy : InitIncludePolicy) (xs : List (Bar P))
    (b : Bar P) (a : MergedBar P) (ha : (klineNormalize policy xs).getLast? = some a)
    (h : hasInclusion a.range b) :
    klineNormalize policy (xs ++ [b]) =
      (klineNormalize policy xs).dropLast ++
        [mergePair (lastDir policy (klineNormalize policy xs)) a (MergedBar.singleton b xs.length)] := by
  cases xs with
  | nil => simp [klineNormalize] at ha
  | cons x rest =>
    set st := loopState 1 policy.initial [] (.singleton x 0) rest
    have hout : klineNormalize policy (x :: rest) = (st.2.2.2 :: st.2.2.1).reverse :=
      loop_eq_loopState 1 policy.initial [] (.singleton x 0) rest
    have ha' : st.2.2.2 = a := by
      rw [hout] at ha
      simpa using ha
    have hfst : st.1 = (x :: rest).length := by
      have := loopState_fst 1 policy.initial [] (.singleton x 0) rest
      simpa [Nat.add_comm] using this
    have hdir : lastDir policy (klineNormalize policy (x :: rest)) = st.2.1 := by
      rw [hout]
      exact lastDir_of_dirInv policy st.2.1 st.2.2.1 st.2.2.2
        (loopState_dirInv policy 1 policy.initial [] (.singleton x 0) rest rfl)
    have hsnoc : klineNormalize policy ((x :: rest) ++ [b]) =
        klineNormalize.loop st.1 st.2.1 st.2.2.1 st.2.2.2 [b] :=
      loop_append 1 policy.initial [] (.singleton x 0) rest [b]
    rw [hsnoc, ha', hfst, hdir, hout]
    simp [klineNormalize.loop, h, List.reverse_cons]

/-- 若 `klineNormalize policy xs` 的末项为 `some a` 且 `a.range` 与 `b` 互不包含，
则追加 `b` 后的规范化输出等于原输出末尾接上 `MergedBar.singleton b xs.length`。 -/
theorem klineNormalize_snoc_of_not_inclusion (policy : InitIncludePolicy) (xs : List (Bar P))
    (b : Bar P) (a : MergedBar P) (ha : (klineNormalize policy xs).getLast? = some a)
    (h : ¬ hasInclusion a.range b) :
    klineNormalize policy (xs ++ [b]) =
      klineNormalize policy xs ++ [MergedBar.singleton b xs.length] := by
  cases xs with
  | nil => simp [klineNormalize] at ha
  | cons x rest =>
    set st := loopState 1 policy.initial [] (.singleton x 0) rest
    have hout : klineNormalize policy (x :: rest) = (st.2.2.2 :: st.2.2.1).reverse :=
      loop_eq_loopState 1 policy.initial [] (.singleton x 0) rest
    have ha' : st.2.2.2 = a := by
      rw [hout] at ha
      simpa using ha
    have hfst : st.1 = (x :: rest).length := by
      have := loopState_fst 1 policy.initial [] (.singleton x 0) rest
      simpa [Nat.add_comm] using this
    have hsnoc : klineNormalize policy ((x :: rest) ++ [b]) =
        klineNormalize.loop st.1 st.2.1 st.2.2.1 st.2.2.2 [b] :=
      loop_append 1 policy.initial [] (.singleton x 0) rest [b]
    rw [hsnoc, ha', hfst, hout, ha']
    simp [klineNormalize.loop, h, List.reverse_cons]

/-! ## 六、前缀稳定 -/

/-- `klineNormalize policy xs` 去掉末项后，是 `klineNormalize policy (xs ++ ys)` 的前缀。 -/
theorem klineNormalize_dropLast_prefix (policy : InitIncludePolicy) (xs ys : List (Bar P)) :
    (klineNormalize policy xs).dropLast <+: klineNormalize policy (xs ++ ys) := by
  cases xs with
  | nil => simp [klineNormalize]
  | cons x rest =>
    set st := loopState 1 policy.initial [] (.singleton x 0) rest
    have hout : klineNormalize policy (x :: rest) = (st.2.2.2 :: st.2.2.1).reverse :=
      loop_eq_loopState 1 policy.initial [] (.singleton x 0) rest
    have happ : klineNormalize policy ((x :: rest) ++ ys) =
        klineNormalize.loop st.1 st.2.1 st.2.2.1 st.2.2.2 ys :=
      loop_append 1 policy.initial [] (.singleton x 0) rest ys
    rw [hout, happ]
    simpa [List.reverse_cons] using loop_doneRev_prefix st.1 st.2.1 st.2.2.1 st.2.2.2 ys

/-- 在输入末尾追加 `ys` 后，规范化输出的长度不小于原输出长度。 -/
theorem klineNormalize_length_mono (policy : InitIncludePolicy) (xs ys : List (Bar P)) :
    (klineNormalize policy xs).length ≤ (klineNormalize policy (xs ++ ys)).length := by
  cases xs with
  | nil => simp [klineNormalize]
  | cons x rest =>
    set st := loopState 1 policy.initial [] (.singleton x 0) rest
    have hout : klineNormalize policy (x :: rest) = (st.2.2.2 :: st.2.2.1).reverse :=
      loop_eq_loopState 1 policy.initial [] (.singleton x 0) rest
    have happ : klineNormalize policy ((x :: rest) ++ ys) =
        klineNormalize.loop st.1 st.2.1 st.2.2.1 st.2.2.2 ys :=
      loop_append 1 policy.initial [] (.singleton x 0) rest ys
    rw [hout, happ]
    simpa using loop_length_ge st.1 st.2.1 st.2.2.1 st.2.2.2 ys

/-- 若 `klineNormalize policy xs` 的末项为 `some a`，则在追加 `ys` 后的规范化输出里，
原末项下标处存在一项 `a'`，其 `source.first` 等于 `a.source.first` 且 `source.last` 不小于 `a.source.last`。 -/
theorem klineNormalize_append_last_source_first (policy : InitIncludePolicy)
    (xs ys : List (Bar P)) (a : MergedBar P)
    (ha : (klineNormalize policy xs).getLast? = some a) :
    ∃ a', (klineNormalize policy (xs ++ ys))[(klineNormalize policy xs).length - 1]? = some a' ∧
      a'.source.first = a.source.first ∧ a.source.last ≤ a'.source.last := by
  cases xs with
  | nil => simp [klineNormalize] at ha
  | cons x rest =>
    set st := loopState 1 policy.initial [] (.singleton x 0) rest
    have hout : klineNormalize policy (x :: rest) = (st.2.2.2 :: st.2.2.1).reverse :=
      loop_eq_loopState 1 policy.initial [] (.singleton x 0) rest
    have ha' : st.2.2.2 = a := by
      rw [hout] at ha
      simpa using ha
    have hhi : st.2.2.2.source.last + 1 = st.1 := by
      have h1 : st.2.2.2.source.last + 1 = 1 + rest.length :=
        loopState_last_source 1 policy.initial [] (.singleton x 0) rest rfl
      have h2 : st.1 = 1 + rest.length :=
        loopState_fst 1 policy.initial [] (.singleton x 0) rest
      omega
    have happ : klineNormalize policy ((x :: rest) ++ ys) =
        klineNormalize.loop st.1 st.2.1 st.2.2.1 st.2.2.2 ys :=
      loop_append 1 policy.initial [] (.singleton x 0) rest ys
    rw [happ, hout]
    simpa [ha'] using loop_at_doneRev_length st.1 st.2.1 st.2.2.1 st.2.2.2 ys hhi

/-! ## 七、初始方向只在首对包含时起作用 -/

/-- 若首两根 `x`、`y` 互不包含，则对任意初始方向策略 `p`、`q` 与余列 `rest`，两者规范化输出相等。 -/
theorem klineNormalize_policy_irrelevant (p q : InitIncludePolicy) (x y : Bar P)
    (rest : List (Bar P)) (h : ¬ hasInclusion x y) :
    klineNormalize p (x :: y :: rest) = klineNormalize q (x :: y :: rest) := by
  simp [klineNormalize, klineNormalize.loop, MergedBar.singleton, h]

/-! ## 八、严格换价等变 -/

/-- 在严格保序嵌入 `f` 下，`mapBarEmb f a` 与 `mapBarEmb f b` 有包含关系等价于 `a` 与 `b` 有包含关系。 -/
theorem hasInclusion_mapBarEmb (f : OrderEmb P Q) (a b : Bar P) :
    hasInclusion (mapBarEmb f a) (mapBarEmb f b) ↔ hasInclusion a b := by
  simp only [hasInclusion, Chan.Proofs.SymmetryBasics.mapBarEmb_contains]

/-- 先以严格保序嵌入 `f` 映射两根合并 K 线再按方向 `d` 合并，等于先合并再以 `f` 映射。 -/
theorem mergePair_mapEmb (f : OrderEmb P Q) (d : Dir) (a b : MergedBar P) :
    mergePair d (mapMergedBar f a) (mapMergedBar f b) = mapMergedBar f (mergePair d a b) :=
  mergePair_mapEmb_aux f d a b

/-- 先逐项经 `mapBarEmb f` 换价再规范化，等于先规范化再逐项经 `mapMergedBar f` 换价。 -/
theorem klineNormalize_mapEmb (f : OrderEmb P Q) (policy : InitIncludePolicy) (xs : List (Bar P)) :
    klineNormalize policy (xs.map (mapBarEmb f)) =
      (klineNormalize policy xs).map (mapMergedBar f) := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    exact loop_mapEmb f 1 policy.initial [] (.singleton x 0) rest

/-- 合并 K 线列表经 `mapMergedBar f` 映射后满足 `IsInclusionFree`，等价于原列表满足 `IsInclusionFree`。 -/
theorem isInclusionFree_mapMergedBar_iff (f : OrderEmb P Q) (bars : List (MergedBar P)) :
    IsInclusionFree (bars.map (mapMergedBar f)) ↔ IsInclusionFree bars := by
  simp only [IsInclusionFree, List.isChain_map, mapMergedBar, hasInclusion_mapBarEmb]

end

end Chan.Proofs.KlineBasics
