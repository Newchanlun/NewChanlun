import Chan.Defs.Dynamics.Divergence
namespace AuditSmallFrame
open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Dynamics DivGeometry
universe u
section FrameIff


theorem frame_iff (r : BlockRule.{0}) (d : Nat) (h : List ℚ) (xs : List (Seg ℚ)) :
    (∃ f : DivFrame r d h, f.stage.steps = xs) ↔
    xs.Pairwise (fun a b => a.source.last ≤ b.source.first) ∧
    (∀ i : Fin xs.length, let s := xs[i.val]
      ∃ p : DirectedEndpoints s, s.source.last < h.length ∧
        bounds? h s.source = some (s.range.lo, s.range.hi) ∧
        h[s.source.first]? = some p.entry ∧ h[s.source.last]? = some p.exit) := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f.chronological, fun i => ⟨f.stage.ledger.price i, f.observed i⟩⟩
  · rintro ⟨ht, hp⟩
    classical
    let l : StageLedger r d xs [0] := {
      price := fun i => Classical.choose (hp i)
      validMarks := by simp
      legal := by simp
      completed := []
      aligned := by simp
      centers := []
      chronological := by simp
      actual := by simp
      respectsCuts := by simp
      accounts := by simp
      origin := 0
      originBounded := by omega
    }
    let de : Decomposition ℚ := ⟨d, r, xs, [0], l, fun i => xs[i]?.map Seg.dir, by simp⟩
    exact ⟨⟨de, rfl, rfl, fun i => Classical.choose_spec (hp i), ht, none, by simp⟩, rfl⟩

end FrameIff

section CoarsenAndStageEndpoints

variable {P : Type u} [LinearOrder P]

private theorem extract_getElem_eq {α : Type _} (xs : List α) {i j k : Nat}
    (hk : k < (xs.extract i j).length) :
    (xs.extract i j)[k] = xs[i + k]'(by simp [List.extract] at hk; omega) := by
  simp [List.extract]

private theorem extract_head_last {α : Type _} (xs : List α) {i j : Nat}
    (hij : i < j) (hj : j ≤ xs.length) :
    ∃ (a : α) (tail : List α),
      xs.extract i j = a :: tail ∧
      a = xs[i]'(by omega) ∧
      (a :: tail).getLast (List.cons_ne_nil a tail) = xs[j - 1]'(by omega) := by
  have hlen : (xs.extract i j).length = j - i := by simp [List.extract]; omega
  cases hx : xs.extract i j with
  | nil => rw [hx] at hlen; simp at hlen; omega
  | cons a tail =>
    refine ⟨a, tail, rfl, ?_, ?_⟩
    · have h0 : (xs.extract i j)[0]'(by omega) = xs[i + 0]'(by omega) :=
        extract_getElem_eq xs (by omega)
      simp only [hx, List.getElem_cons_zero, Nat.add_zero] at h0
      exact h0
    · have hlast_idx : (a :: tail).length - 1 < (a :: tail).length := by simp
      have hl : (a :: tail).getLast (List.cons_ne_nil a tail) =
          (a :: tail)[(a :: tail).length - 1]'hlast_idx := List.getLast_eq_getElem _
      rw [hl]
      have hlen' : (a :: tail).length = j - i := by rw [← hx]; exact hlen
      have hget : (xs.extract i j)[j - i - 1]'(by omega) = xs[i + (j - i - 1)]'(by omega) :=
        extract_getElem_eq xs (by omega)
      have hidx : (a :: tail).length - 1 = j - i - 1 := by omega
      have hsum : i + (j - i - 1) = j - 1 := by omega
      simp only [hx] at hget
      have hget2 : (a :: tail)[(a :: tail).length - 1]'hlast_idx = (a :: tail)[j - i - 1]'(by omega) := by
        congr 1
      rw [hget2, hget]
      congr 1


theorem coarsen_first_endpoints {xs : List (Seg P)} {i j : Nat} {u : Seg P}
    (hc : BlockRule.coarsen xs i j .firstSegment = some u) :
    ∃ (hi : i < xs.length) (hj1 : j - 1 < xs.length),
      i < j ∧ j ≤ xs.length ∧
      u.entry = (xs[i]'hi).entry ∧
      u.exit = (xs[j - 1]'hj1).exit ∧
      u.dir = CoarseDirPolicy.firstSegment.dirOf (xs[i]'hi) := by
  unfold BlockRule.coarsen at hc
  split at hc
  · rename_i hcond
    obtain ⟨hij, hj⟩ := hcond
    obtain ⟨a, tail, hx, ha, hz⟩ := extract_head_last xs hij hj
    rw [hx] at hc
    simp only [Option.some.injEq] at hc
    subst u
    refine ⟨by omega, by omega, hij, hj, ?_, ?_, ?_⟩
    · simp [ha]
    · simp [hz]
    · dsimp only
      rw [ha]
  · contradiction


def StageEndpointsAligned (base : AltSeq P) (st : Stage P) : Prop :=
  ∃ hlen : st.raw.length = st.items.length + 1,
    st.raw.Pairwise (· < ·) ∧
    (∀ r ∈ st.raw, r ≤ base.items.length) ∧
    ∀ (k : Nat) (hk : k < st.items.length),
      let r0 := st.raw[k]'(by omega)
      let r1 := st.raw[k + 1]'(by omega)
      ∃ (h0 : r0 < base.items.length) (h1 : r1 - 1 < base.items.length),
        r0 < r1 ∧
        st.items[k].entry = (base.items[r0]'h0).entry ∧
        st.items[k].exit = (base.items[r1 - 1]'h1).exit

private theorem stage_bottom_aligned (base : AltSeq P) :
    StageEndpointsAligned base (Stage.bottom base) := by
  refine ⟨by simp [Stage.bottom], by simp [Stage.bottom, List.pairwise_lt_range], ?_, ?_⟩
  · intro r hr
    simp only [Stage.bottom, List.mem_range] at hr
    omega
  · intro k hk
    have hk' : k < base.items.length := hk
    refine ⟨by simp [Stage.bottom]; exact hk', by simp [Stage.bottom]; exact hk',
      by simp [Stage.bottom], ?_, ?_⟩
    · simp [Stage.bottom]
    · simp [Stage.bottom]

private theorem zip_getElem_aux {α : Type _} (l : List α) {k : Nat}
    (hk : k + 1 < l.length) :
    (l.zip l.tail)[k]'(by simp; omega) = (l[k]'(by omega), l[k + 1]'hk) := by
  simp [List.getElem_zip, List.getElem_tail]

private theorem mapM_coarsen_spec {xs ys : List (Seg P)} {pairs : List (Nat × Nat)}
    (hm : pairs.mapM (fun p => BlockRule.coarsen xs p.1 p.2 .firstSegment) = some ys) :
    ∃ hlen : ys.length = pairs.length,
      ∀ (k : Nat) (hk : k < pairs.length),
        BlockRule.coarsen xs pairs[k].1 pairs[k].2 .firstSegment = some (ys[k]'(by omega)) := by
  induction pairs generalizing ys with
  | nil =>
    simp at hm
    subst ys
    exact ⟨rfl, fun k hk => by simp at hk⟩
  | cons p ps ih =>
    simp only [List.mapM_cons, bind, Option.bind] at hm
    cases hc : BlockRule.coarsen xs p.1 p.2 .firstSegment with
    | none => simp [hc] at hm
    | some u =>
      rw [hc] at hm
      cases hrest : ps.mapM (fun q => BlockRule.coarsen xs q.1 q.2 .firstSegment) with
      | none => simp [hrest] at hm
      | some us =>
        rw [hrest] at hm
        simp only [pure, Option.some.injEq] at hm
        subst ys
        obtain ⟨hlen, hget⟩ := ih hrest
        refine ⟨by simp [hlen], ?_⟩
        intro k hk
        cases k with
        | zero => exact hc
        | succ k' => exact hget k' (by simp at hk; omega)

private theorem map_idxOf_getElem {raw marks : List Nat}
    (hsub : ∀ m ∈ marks, m ∈ raw) {k : Nat} (hk : k < marks.length) :
    raw[(marks.map raw.idxOf)[k]'(by simp; exact hk)]'(by
      simp only [List.getElem_map]
      exact List.idxOf_lt_length_of_mem (hsub _ (List.getElem_mem hk))) = marks[k] := by
  simp only [List.getElem_map]
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (hsub _ (List.getElem_mem hk)))

private theorem pairwise_strict_of_idxOf_chain {raw marks : List Nat}
    (hp : raw.Pairwise (· < ·)) (hsub : ∀ m ∈ marks, m ∈ raw)
    (hch : (marks.map raw.idxOf).IsChain (· < ·)) :
    marks.Pairwise (· < ·) := by
  have hp_idx : (marks.map raw.idxOf).Pairwise (· < ·) :=
    List.isChain_iff_pairwise.mp hch
  rw [List.pairwise_iff_getElem] at hp_idx ⊢
  intro i j hi hj hij
  have hlt : raw.idxOf marks[i] < raw.idxOf marks[j] := by
    have h := hp_idx i j (by simp; exact hi) (by simp; exact hj) hij
    rw [List.getElem_map, List.getElem_map] at h
    exact h
  have hi_raw := map_idxOf_getElem hsub hi
  have hj_raw := map_idxOf_getElem hsub hj
  simp only [List.getElem_map] at hi_raw hj_raw
  rw [← hi_raw, ← hj_raw]
  exact (List.pairwise_iff_getElem.mp hp) _ _
    (List.idxOf_lt_length_of_mem (hsub _ (List.getElem_mem hi)))
    (List.idxOf_lt_length_of_mem (hsub _ (List.getElem_mem hj)))
    hlt


theorem stage_ascend_aligned {base : AltSeq P} {st up : Stage P} {marks localCuts : List Nat}
    (hal : StageEndpointsAligned base st)
    (hasc : st.ascend .firstSegment marks = some (localCuts, up)) :
    StageEndpointsAligned base up := by
  obtain ⟨hst_len, hst_pw, hst_bnd, hst_al⟩ := hal
  unfold Stage.ascend at hasc
  split at hasc
  · contradiction
  · rename_i hok
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, not_lt,
      Bool.not_eq_false] at hok
    have hsub : ∀ m ∈ marks, m ∈ st.raw := fun m hm => by
      simpa using List.all_eq_true.mp hok.2 m hm
    simp only [bind, Option.bind] at hasc
    set lc := marks.map (fun j => st.raw.idxOf j)
    cases hm : (lc.zip lc.tail).mapM (fun p => BlockRule.coarsen st.items p.1 p.2 .firstSegment) with
    | none => simp [hm] at hasc
    | some ys =>
      rw [hm] at hasc
      simp only [Option.some.injEq, Prod.mk.injEq] at hasc
      obtain ⟨hlc, hup⟩ := hasc
      subst up
      subst localCuts
      obtain ⟨hylen, hyget⟩ := mapM_coarsen_spec hm
      have hlc_len : lc.length = marks.length := List.length_map _
      have hpair_len : (lc.zip lc.tail).length = marks.length - 1 := by
        simp [List.length_zip, List.length_tail, hlc_len]
      have hmarks_len : marks.length = ys.length + 1 := by omega
      have hch : lc.IsChain (· < ·) := by
        rw [List.isChain_iff_getElem]
        intro k hk
        have hkp : k < (lc.zip lc.tail).length := by omega
        have hck := hyget k hkp
        rw [zip_getElem_aux lc hk] at hck
        exact (coarsen_first_endpoints hck).2.2.1
      have hmarks_pw : marks.Pairwise (· < ·) :=
        pairwise_strict_of_idxOf_chain hst_pw hsub hch
      refine ⟨hmarks_len, hmarks_pw, fun r hr => hst_bnd r (hsub r hr), ?_⟩
      intro k hk
      change k < ys.length at hk
      have hkp : k < (lc.zip lc.tail).length := by omega
      have hck := hyget k hkp
      have hpair_k : (lc.zip lc.tail)[k]'hkp = (lc[k]'(by omega), lc[k + 1]'(by omega)) :=
        zip_getElem_aux lc (by omega)
      rw [hpair_k] at hck
      obtain ⟨hi_st, hj1_st, hij, hj_st, hent, hext, _⟩ := coarsen_first_endpoints hck
      set i0 := lc[k]'(by omega)
      set j0 := lc[k + 1]'(by omega)
      have hraw_i0 : st.raw[i0]'(by omega) = marks[k]'(by omega) :=
        map_idxOf_getElem hsub (by omega)
      have hraw_j0 : st.raw[j0]'(by omega) = marks[k + 1]'(by omega) :=
        map_idxOf_getElem hsub (by omega)
      obtain ⟨hb0, _, _, hst_en, _⟩ := hst_al i0 hi_st
      obtain ⟨_, hb1, _, _, hst_ex⟩ := hst_al (j0 - 1) hj1_st
      have hj1_succ : j0 - 1 + 1 = j0 := by omega
      have hr1_eq : st.raw[j0 - 1 + 1]'(by omega) = marks[k + 1]'(by omega) := by
        simpa [hj1_succ] using hraw_j0
      have hlt_marks : marks[k]'(by omega) < marks[k + 1]'(by omega) :=
        (List.pairwise_iff_getElem.mp hmarks_pw) k (k + 1) (by omega) (by omega) (by omega)
      refine ⟨hraw_i0 ▸ hb0, hr1_eq ▸ hb1, hlt_marks, ?_, ?_⟩
      · rw [hent, hst_en]
        congr 1
        simp [hraw_i0]
      · rw [hext, hst_ex]
        congr 1
        simp [hr1_eq]

private theorem realize_aligned {base : AltSeq P} {st top : Stage P} {cuts : List (List Nat)}
    {levels : List (Stage P × List Nat)}
    (hal : StageEndpointsAligned base st)
    (hreal : realize .firstSegment st cuts = some (levels, top)) :
    (∀ entry ∈ levels, StageEndpointsAligned base entry.1) ∧ StageEndpointsAligned base top := by
  induction cuts generalizing st levels with
  | nil =>
    simp [realize] at hreal
    obtain ⟨rfl, rfl⟩ := hreal
    exact ⟨by simp, hal⟩
  | cons row rows ih =>
    simp only [realize, bind, Option.bind] at hreal
    cases ha : st.ascend .firstSegment row with
    | none => simp [ha] at hreal
    | some p =>
      obtain ⟨lc, up⟩ := p
      simp only [ha] at hreal
      cases hr : realize .firstSegment up rows with
      | none => simp [hr] at hreal
      | some q =>
        obtain ⟨more, last⟩ := q
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at hreal
        obtain ⟨rfl, rfl⟩ := hreal
        have hup := stage_ascend_aligned hal ha
        obtain ⟨hmore, htop⟩ := ih hup hr
        refine ⟨?_, htop⟩
        intro entry hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hm
        · exact hal
        · exact hmore entry hm


theorem tower_allStages_base_endpoints {r : BlockRule.{u}} {base : AltSeq P}
    (t : LevelTower r .firstSegment base) {levels : List (Stage P × List Nat)} {top : Stage P}
    (hs : t.stages? = some (levels, top)) :
    ∀ st ∈ levels.map Prod.fst ++ [top], StageEndpointsAligned base st := by
  obtain ⟨hlev, htop⟩ := realize_aligned (stage_bottom_aligned base) hs
  intro st hmem
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hmem
  rcases hmem with ⟨entry, hentry, rfl⟩ | rfl
  · exact hlev entry hentry
  · exact htop


end CoarsenAndStageEndpoints
section HistoryBoundAndDivFrame


def HistoryBoundContig (h : List ℚ) (xs : List (Seg ℚ)) : Prop :=
  xs.Pairwise (fun a b => a.source.last ≤ b.source.first) ∧
  xs.IsChain (fun a b => b.source.first ≤ a.source.last + 1) ∧
  ∀ s ∈ xs,
    s.source.last < h.length ∧
    bounds? h s.source = some (s.range.lo, s.range.hi) ∧
    h[s.source.first]? = some s.entry ∧
    h[s.source.last]? = some s.exit

private theorem samples_nonempty {h : List ℚ} {w : Span} (hl : w.last < h.length) :
    samples h w ≠ [] := by
  intro hem
  have hlen : (samples h w).length = w.last + 1 - w.first := by
    simp [samples, List.extract]
    have := w.ordered
    omega
  rw [hem] at hlen
  have := w.ordered
  simp at hlen
  omega

private theorem mem_samples_iff {h : List ℚ} {w : Span} (hl : w.last < h.length) (x : ℚ) :
    x ∈ samples h w ↔ ∃ k, w.first ≤ k ∧ k ≤ w.last ∧ h[k]? = some x := by
  have hord := w.ordered
  unfold samples
  constructor
  · intro hm
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hm
    have hidx' : idx < w.last + 1 - w.first := by simp [List.extract] at hidx; omega
    refine ⟨w.first + idx, by omega, by omega, ?_⟩
    have hlt : w.first + idx < h.length := by omega
    rw [List.getElem?_eq_getElem hlt]
    congr 1
    simpa [List.extract] using hget
  · rintro ⟨k, h1, h2, hk⟩
    have hlt : k < h.length := (List.getElem?_eq_some_iff.mp hk).1
    have hval : h[k]'hlt = x := (List.getElem?_eq_some_iff.mp hk).2
    have hidx : k - w.first < (h.extract w.first (w.last + 1)).length := by
      simp [List.extract]; omega
    have hget : (h.extract w.first (w.last + 1))[k - w.first]'hidx = h[k]'hlt := by
      simp [List.extract, show w.first + (k - w.first) = k by omega]
    rw [← hval, ← hget]
    exact List.getElem_mem hidx

private theorem bounds_eq_some_iff {h : List ℚ} {w : Span} {lo hi : ℚ} (hl : w.last < h.length) :
    bounds? h w = some (lo, hi) ↔
      (lo ∈ samples h w ∧ ∀ x ∈ samples h w, lo ≤ x) ∧
      (hi ∈ samples h w ∧ ∀ x ∈ samples h w, x ≤ hi) := by
  unfold bounds?
  have hnot : ¬ (w.last ≥ h.length) := by omega
  simp only [hnot, ↓reduceIte, bind, Option.bind, pure]
  cases hmn : (samples h w).min? with
  | none =>
    have hem := List.min?_eq_none_iff.mp hmn
    exact False.elim (samples_nonempty hl hem)
  | some m =>
    cases hmx : (samples h w).max? with
    | none =>
      have hem := List.max?_eq_none_iff.mp hmx
      exact False.elim (samples_nonempty hl hem)
    | some M =>
      have hm_spec := List.min?_eq_some_iff.mp hmn
      have hM_spec := List.max?_eq_some_iff.mp hmx
      simp only [Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨hm_spec, hM_spec⟩
      · rintro ⟨⟨hm_in, hm_le⟩, ⟨hM_in, hM_ge⟩⟩
        exact ⟨le_antisymm (hm_spec.2 lo hm_in) (hm_le m hm_spec.1),
               le_antisymm (hM_ge M hM_spec.1) (hM_spec.2 hi hM_in)⟩

private theorem bounds_join_contig {h : List ℚ} {w1 w2 : Span} {lo1 hi1 lo2 hi2 : ℚ}
    (h1l : w1.last < h.length) (h2l : w2.last < h.length)
    (hord : w1.last ≤ w2.first) (hcontig : w2.first ≤ w1.last + 1)
    (hb1 : bounds? h w1 = some (lo1, hi1)) (hb2 : bounds? h w2 = some (lo2, hi2)) :
    bounds? h (w1.join w2) = some (min lo1 lo2, max hi1 hi2) := by
  have hj_first : (w1.join w2).first = w1.first := by
    simp [Span.join]
    have := w1.ordered; have := w2.ordered; omega
  have hj_last : (w1.join w2).last = w2.last := by
    simp [Span.join]
    have := w1.ordered; have := w2.ordered; omega
  have hjl : (w1.join w2).last < h.length := hj_last ▸ h2l
  have hmem_union : ∀ x, x ∈ samples h (w1.join w2) ↔ x ∈ samples h w1 ∨ x ∈ samples h w2 := by
    intro x
    rw [mem_samples_iff hjl, mem_samples_iff h1l, mem_samples_iff h2l, hj_first, hj_last]
    constructor
    · rintro ⟨k, hk1, hk2, hxk⟩
      by_cases hle : k ≤ w1.last
      · exact Or.inl ⟨k, hk1, hle, hxk⟩
      · exact Or.inr ⟨k, by omega, hk2, hxk⟩
    · rintro (⟨k, hk1, hk2, hxk⟩ | ⟨k, hk1, hk2, hxk⟩)
      · have := w2.ordered; exact ⟨k, hk1, by omega, hxk⟩
      · have := w1.ordered; exact ⟨k, by omega, hk2, hxk⟩
  obtain ⟨⟨m1_in, m1_le⟩, ⟨M1_in, M1_ge⟩⟩ := (bounds_eq_some_iff h1l).mp hb1
  obtain ⟨⟨m2_in, m2_le⟩, ⟨M2_in, M2_ge⟩⟩ := (bounds_eq_some_iff h2l).mp hb2
  refine (bounds_eq_some_iff hjl).mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rcases min_choice lo1 lo2 with hmin | hmin <;> rw [hmin, hmem_union]
    · exact Or.inl m1_in
    · exact Or.inr m2_in
  · intro x hx
    rcases (hmem_union x).mp hx with h1 | h2
    · exact le_trans (min_le_left _ _) (m1_le x h1)
    · exact le_trans (min_le_right _ _) (m2_le x h2)
  · rcases max_choice hi1 hi2 with hmax | hmax <;> rw [hmax, hmem_union]
    · exact Or.inl M1_in
    · exact Or.inr M2_in
  · intro x hx
    rcases (hmem_union x).mp hx with h1 | h2
    · exact le_trans (M1_ge x h1) (le_max_left _ _)
    · exact le_trans (M2_ge x h2) (le_max_right _ _)

private theorem foldl_span_bounds {h : List ℚ} (a : Seg ℚ) (tail : List (Seg ℚ))
    (hpw : (a :: tail).Pairwise (fun x y => x.source.last ≤ y.source.first))
    (hch : (a :: tail).IsChain (fun x y => y.source.first ≤ x.source.last + 1))
    (hb : ∀ s ∈ a :: tail,
      s.source.last < h.length ∧
      bounds? h s.source = some (s.range.lo, s.range.hi)) :
    let sp := tail.foldl (fun source s => source.join s.source) a.source
    let hull := hullInterval a.range (tail.map Seg.range)
    let z := (a :: tail).getLast (List.cons_ne_nil a tail)
    sp.first = a.source.first ∧
    sp.last = z.source.last ∧
    sp.last < h.length ∧
    bounds? h sp = some (hull.lo, hull.hi) := by
  suffices ∀ (accSp : Span) (accBar : Bar ℚ) (prevLast : Span) (rest : List (Seg ℚ)),
      accSp.last = prevLast.last →
      accSp.last < h.length →
      bounds? h accSp = some (accBar.lo, accBar.hi) →
      (∀ s ∈ rest, prevLast.last ≤ s.source.first) →
      rest.Pairwise (fun x y => x.source.last ≤ y.source.first) →
      (∀ b bs, rest = b :: bs → b.source.first ≤ prevLast.last + 1) →
      rest.IsChain (fun x y => y.source.first ≤ x.source.last + 1) →
      (∀ s ∈ rest, s.source.last < h.length ∧ bounds? h s.source = some (s.range.lo, s.range.hi)) →
      let sp := rest.foldl (fun source s => source.join s.source) accSp
      let hull := hullInterval accBar (rest.map Seg.range)
      sp.first = accSp.first ∧
      sp.last = (match rest with | [] => prevLast.last | b :: bs => ((b :: bs).getLast (List.cons_ne_nil b bs)).source.last) ∧
      sp.last < h.length ∧
      bounds? h sp = some (hull.lo, hull.hi) by
    have ha := hb a List.mem_cons_self
    have hpw_c := List.pairwise_cons.mp hpw
    have hch_hd : ∀ b bs, tail = b :: bs → b.source.first ≤ a.source.last + 1 := by
      intro b bs ht; subst ht; exact (List.isChain_cons_cons.mp hch).1
    have hch_tl : tail.IsChain (fun x y => y.source.first ≤ x.source.last + 1) := by
      cases tail with
      | nil => exact .nil
      | cons b bs => exact (List.isChain_cons_cons.mp hch).2
    have hres := this a.source a.range a.source tail rfl ha.1 ha.2 hpw_c.1 hpw_c.2 hch_hd hch_tl
      (fun s hs => hb s (List.mem_cons_of_mem _ hs))
    cases tail with
    | nil => simpa using hres
    | cons b bs => simpa using hres
  intro accSp accBar prevLast rest
  induction rest generalizing accSp accBar prevLast with
  | nil =>
    intro hlast hal hba _ _ _ _ _
    exact ⟨rfl, hlast, hal, hba⟩
  | cons b bs ih =>
    intro hlast hal hba hle_rest hpw_rest hcont_b hch_rest hb_rest
    have hb0 := hb_rest b List.mem_cons_self
    have hord_ab : accSp.last ≤ b.source.first := hlast ▸ hle_rest b List.mem_cons_self
    have hcont_ab : b.source.first ≤ accSp.last + 1 := hlast ▸ hcont_b b bs rfl
    let nextSp := accSp.join b.source
    let nextBar : Bar ℚ := ⟨min accBar.lo b.range.lo, max accBar.hi b.range.hi,
      le_trans (min_le_left _ _) (le_trans accBar.ordered (le_max_left _ _))⟩
    have hn_first : nextSp.first = accSp.first := by
      simp [nextSp, Span.join]; have := accSp.ordered; have := b.source.ordered; omega
    have hn_last : nextSp.last = b.source.last := by
      simp [nextSp, Span.join]; have := accSp.ordered; have := b.source.ordered; omega
    have hn_bounds : bounds? h nextSp = some (nextBar.lo, nextBar.hi) :=
      bounds_join_contig hal hb0.1 hord_ab hcont_ab hba hb0.2
    have hpw_b := List.pairwise_cons.mp hpw_rest
    have hch_next_hd : ∀ c cs, bs = c :: cs → c.source.first ≤ b.source.last + 1 := by
      intro c cs hbs; subst hbs; exact (List.isChain_cons_cons.mp hch_rest).1
    have hch_next_tl : bs.IsChain (fun x y => y.source.first ≤ x.source.last + 1) := by
      cases bs with
      | nil => exact .nil
      | cons c cs => exact (List.isChain_cons_cons.mp hch_rest).2
    have hrec := ih nextSp nextBar b.source hn_last (hn_last ▸ hb0.1) hn_bounds
      hpw_b.1 hpw_b.2 hch_next_hd hch_next_tl (fun s hs => hb_rest s (List.mem_cons_of_mem _ hs))
    cases bs with
    | nil =>
      simpa [nextSp, nextBar, hullInterval, hn_first] using hrec
    | cons c cs =>
      simpa [nextSp, nextBar, hullInterval, hn_first] using hrec

private theorem pairwise_extract {α : Type _} {R : α → α → Prop} {xs : List α}
    (h : xs.Pairwise R) (i j : Nat) : (xs.extract i j).Pairwise R := by
  rw [List.extract_eq_take_drop]
  exact (h.drop (i := i)).take

private theorem isChain_extract {α : Type _} {R : α → α → Prop} {xs : List α}
    (h : xs.IsChain R) (i j : Nat) : (xs.extract i j).IsChain R := by
  rw [List.extract_eq_take_drop]
  exact (h.drop i).take (j - i)

private theorem mem_extract_imp {α : Type _} {xs : List α} {i j : Nat} {x : α}
    (hx : x ∈ xs.extract i j) : x ∈ xs := by
  rw [List.extract_eq_take_drop] at hx
  exact List.mem_of_mem_drop (List.mem_of_mem_take hx)


theorem coarsen_preserves_historyBound {h : List ℚ} {xs : List (Seg ℚ)} {i j : Nat} {u : Seg ℚ}
    (hb : HistoryBoundContig h xs)
    (hc : BlockRule.coarsen xs i j .firstSegment = some u) :
    ∃ (hi : i < xs.length) (hj1 : j - 1 < xs.length),
      u.source.first = (xs[i]'hi).source.first ∧
      u.source.last = (xs[j - 1]'hj1).source.last ∧
      u.source.last < h.length ∧
      bounds? h u.source = some (u.range.lo, u.range.hi) ∧
      h[u.source.first]? = some u.entry ∧
      h[u.source.last]? = some u.exit := by
  unfold BlockRule.coarsen at hc
  split at hc
  · rename_i hcond
    obtain ⟨hij, hj⟩ := hcond
    obtain ⟨a, tail, hx, ha, hz⟩ := extract_head_last xs hij hj
    rw [hx] at hc
    simp only [Option.some.injEq] at hc
    subst u
    have hpw_ex : (a :: tail).Pairwise (fun x y => x.source.last ≤ y.source.first) := by
      rw [← hx]; exact pairwise_extract hb.1 i j
    have hch_ex : (a :: tail).IsChain (fun x y => y.source.first ≤ x.source.last + 1) := by
      rw [← hx]; exact isChain_extract hb.2.1 i j
    have hb_ex : ∀ s ∈ a :: tail,
        s.source.last < h.length ∧ bounds? h s.source = some (s.range.lo, s.range.hi) := by
      intro s hs
      have hm : s ∈ xs := mem_extract_imp (hx ▸ hs)
      have hms := hb.2.2 s hm
      exact ⟨hms.1, hms.2.1⟩
    have hfold := foldl_span_bounds a tail hpw_ex hch_ex hb_ex
    have ha_mem : a ∈ xs := mem_extract_imp (by rw [hx]; exact List.mem_cons_self)
    have hz_mem : (a :: tail).getLast (List.cons_ne_nil a tail) ∈ xs :=
      mem_extract_imp (by rw [hx]; exact List.getLast_mem (List.cons_ne_nil a tail))
    have ha_info := hb.2.2 a ha_mem
    have hz_info := hb.2.2 _ hz_mem
    refine ⟨by omega, by omega, ?_, ?_, hfold.2.2.1, hfold.2.2.2, ?_, ?_⟩
    · simpa [ha] using hfold.1
    · simpa [hz] using hfold.2.1
    · simpa [hfold.1] using ha_info.2.2.1
    · simpa [hfold.2.1] using hz_info.2.2.2
  · contradiction


theorem stage_ascend_historyBoundContig {h : List ℚ} {st up : Stage ℚ} {marks localCuts : List Nat}
    (hb : HistoryBoundContig h st.items)
    (hasc : st.ascend .firstSegment marks = some (localCuts, up)) :
    HistoryBoundContig h up.items := by
  unfold Stage.ascend at hasc
  split at hasc
  · contradiction
  · rename_i hok
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, not_lt,
      Bool.not_eq_false] at hok
    simp only [bind, Option.bind] at hasc
    set lc := marks.map (fun j => st.raw.idxOf j)
    cases hm : (lc.zip lc.tail).mapM (fun p => BlockRule.coarsen st.items p.1 p.2 .firstSegment) with
    | none => simp [hm] at hasc
    | some ys =>
      rw [hm] at hasc
      simp only [Option.some.injEq, Prod.mk.injEq] at hasc
      obtain ⟨_, hup⟩ := hasc
      subst up
      obtain ⟨hylen, hyget⟩ := mapM_coarsen_spec hm
      have hlc_len : lc.length = marks.length := List.length_map _
      have hpair_len : (lc.zip lc.tail).length = lc.length - 1 := by
        simp [List.length_zip, List.length_tail]
      have hch : lc.IsChain (· < ·) := by
        rw [List.isChain_iff_getElem]
        intro k hk
        have hkp : k < (lc.zip lc.tail).length := by omega
        have hck := hyget k hkp
        rw [zip_getElem_aux lc hk] at hck
        exact (coarsen_first_endpoints hck).2.2.1
      have hlc_pw : lc.Pairwise (· < ·) := List.isChain_iff_pairwise.mp hch
      have hseg_spec : ∀ (k : Nat) (hk : k < ys.length),
          let i := lc[k]'(by omega)
          let j := lc[k + 1]'(by omega)
          ∃ (hi : i < st.items.length) (hj1 : j - 1 < st.items.length),
            i < j ∧ j ≤ st.items.length ∧
            ys[k].source.first = (st.items[i]'hi).source.first ∧
            ys[k].source.last = (st.items[j - 1]'hj1).source.last ∧
            ys[k].source.last < h.length ∧
            bounds? h ys[k].source = some (ys[k].range.lo, ys[k].range.hi) ∧
            h[ys[k].source.first]? = some ys[k].entry ∧
            h[ys[k].source.last]? = some ys[k].exit := by
        intro k hk
        have hkp : k < (lc.zip lc.tail).length := by omega
        have hck := hyget k hkp
        have hpair_k : (lc.zip lc.tail)[k]'hkp = (lc[k]'(by omega), lc[k + 1]'(by omega)) :=
          zip_getElem_aux lc (by omega)
        rw [hpair_k] at hck
        obtain ⟨hi, hj1, hf, hl, hlt, hbd, hen, hex⟩ := coarsen_preserves_historyBound hb hck
        obtain ⟨_, _, hij, hjle, _, _, _⟩ := coarsen_first_endpoints hck
        exact ⟨hi, hj1, hij, hjle, hf, hl, hlt, hbd, hen, hex⟩
      change HistoryBoundContig h ys
      refine ⟨?_, ?_, ?_⟩
      · rw [List.pairwise_iff_getElem]
        intro p q hp hq hpq
        obtain ⟨_, hp_j1, _, _, _, hp_last, _, _, _, _⟩ := hseg_spec p hp
        obtain ⟨hq_i, _, _, _, hq_first, _, _, _, _, _⟩ := hseg_spec q hq
        rw [hp_last, hq_first]
        have hle_idx : lc[p + 1]'(by omega) - 1 < lc[q]'(by omega) := by
          by_cases heq : p + 1 = q
          · subst heq
            have hpos : 0 < lc[p + 1]'(by omega) := by
              have := (List.pairwise_iff_getElem.mp hlc_pw) p (p + 1) (by omega) (by omega) (by omega)
              omega
            omega
          · have hlt_pq : lc[p + 1]'(by omega) < lc[q]'(by omega) :=
              (List.pairwise_iff_getElem.mp hlc_pw) (p + 1) q (by omega) (by omega) (by omega)
            omega
        exact (List.pairwise_iff_getElem.mp hb.1) _ _ hp_j1 hq_i hle_idx
      · rw [List.isChain_iff_getElem]
        intro k hk
        obtain ⟨_, hk_j1, _, _, _, hk_last, _, _, _, _⟩ := hseg_spec k (by omega)
        obtain ⟨hk1_i, _, _, _, hk1_first, _, _, _, _, _⟩ := hseg_spec (k + 1) hk
        rw [hk_last, hk1_first]
        have hpos : 0 < lc[k + 1]'(by omega) := by
          have := (List.pairwise_iff_getElem.mp hlc_pw) k (k + 1) (by omega) (by omega) (by omega)
          omega
        have hch_st := List.isChain_iff_getElem.mp hb.2.1 (lc[k + 1]'(by omega) - 1) (by omega)
        simpa [show lc[k + 1]'(by omega) - 1 + 1 = lc[k + 1]'(by omega) by omega] using hch_st
      · intro s hs
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
        obtain ⟨_, _, _, _, _, _, hlt, hbd, hen, hex⟩ := hseg_spec k hk
        exact ⟨hlt, hbd, hen, hex⟩

private theorem realize_historyBoundContig {h : List ℚ} {st top : Stage ℚ} {cuts : List (List Nat)}
    {levels : List (Stage ℚ × List Nat)}
    (hb : HistoryBoundContig h st.items)
    (hreal : realize .firstSegment st cuts = some (levels, top)) :
    (∀ entry ∈ levels, HistoryBoundContig h entry.1.items) ∧ HistoryBoundContig h top.items := by
  induction cuts generalizing st levels with
  | nil =>
    simp [realize] at hreal
    obtain ⟨rfl, rfl⟩ := hreal
    exact ⟨by simp, hb⟩
  | cons row rows ih =>
    simp only [realize, bind, Option.bind] at hreal
    cases ha : st.ascend .firstSegment row with
    | none => simp [ha] at hreal
    | some p =>
      obtain ⟨lc, up⟩ := p
      simp only [ha] at hreal
      cases hr : realize .firstSegment up rows with
      | none => simp [hr] at hreal
      | some q =>
        obtain ⟨more, last⟩ := q
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at hreal
        obtain ⟨rfl, rfl⟩ := hreal
        have hup := stage_ascend_historyBoundContig hb ha
        obtain ⟨hmore, htop⟩ := ih hup hr
        refine ⟨?_, htop⟩
        intro entry hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hm
        · exact hb
        · exact hmore entry hm


theorem divFrame_exists_of_historyBoundContig (r : BlockRule.{0}) (d : Nat)
    {h : List ℚ} {xs : List (Seg ℚ)} (hb : HistoryBoundContig h xs) :
    ∃ f : DivFrame r d h, f.stage.steps = xs := by
  refine (frame_iff r d h xs).mpr ⟨hb.1, fun i => ?_⟩
  have hi := hb.2.2 xs[i.val] (List.getElem_mem i.isLt)
  let s := xs[i.val]
  have mm := (bounds_eq_some_iff hi.1).mp hi.2.1
  have en : s.entry ∈ samples h s.source := (mem_samples_iff hi.1 _).mpr
    ⟨s.source.first, le_rfl, s.source.ordered, hi.2.2.1⟩
  have ex : s.exit ∈ samples h s.source := (mem_samples_iff hi.1 _).mpr
    ⟨s.source.last, s.source.ordered, le_rfl, hi.2.2.2⟩
  have hd : match s.priceDir with | .up => s.entry ≤ s.exit | .down => s.exit ≤ s.entry := by
    unfold Seg.priceDir
    by_cases h1 : s.entry < s.exit
    · simp [h1, le_of_lt h1]
    · by_cases h2 : s.exit < s.entry
      · simp [h1,h2,le_of_lt h2]
      · have he : s.entry = s.exit := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        cases s.dir <;> simp [he]
  let p : DirectedEndpoints s := ⟨s.entry,s.exit,⟨mm.1.2 _ en,mm.2.2 _ en⟩,
      ⟨mm.1.2 _ ex,mm.2.2 _ ex⟩,⟨rfl,rfl⟩,hd⟩
  exact ⟨p, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2⟩


theorem tower_allStages_divFrame_exists {r : BlockRule.{0}} {h : List ℚ} {base : AltSeq ℚ}
    (hb : HistoryBoundContig h base.items)
    (t : LevelTower r .firstSegment base) {levels : List (Stage ℚ × List Nat)} {top : Stage ℚ}
    (hs : t.stages? = some (levels, top)) :
    (∀ d, ∀ st marks, levels[d]? = some (st, marks) →
      ∃ f : DivFrame r d h, f.stage.steps = st.items) ∧
    (∃ f : DivFrame r levels.length h, f.stage.steps = top.items) := by
  obtain ⟨hlev, htop⟩ := realize_historyBoundContig hb hs
  refine ⟨?_, divFrame_exists_of_historyBoundContig r levels.length htop⟩
  intro d st marks hget
  have hmem : (st, marks) ∈ levels := List.mem_of_getElem? hget
  exact divFrame_exists_of_historyBoundContig r d (hlev (st, marks) hmem)

end HistoryBoundAndDivFrame


#print axioms tower_allStages_divFrame_exists
end AuditSmallFrame
