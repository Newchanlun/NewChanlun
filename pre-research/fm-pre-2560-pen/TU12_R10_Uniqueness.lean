import INV2_Dual

namespace Fm2560

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path

universe u
variable {P : Type u} [LinearOrder P]

/-! ## 第一部分：无包含序列的几何性质与内部极值分型存在性 -/

theorem strictUp_or_strictDown_of_not_hasInclusion {a b : Bar P}
    (h : ¬ hasInclusion a b) : a.strictUp b ∨ b.strictUp a := by
  unfold hasInclusion Bar.contains Bar.strictUp at *
  push_neg at h
  obtain ⟨h1, h2⟩ := h
  rcases lt_trichotomy a.lo b.lo with hlt | heq | hgt
  · left; exact ⟨hlt, h1 (le_of_lt hlt)⟩
  · exfalso
    rcases le_total a.hi b.hi with hle | hle
    · exact not_lt_of_ge hle (h2 (le_of_eq heq.symm))
    · exact not_lt_of_ge hle (h1 (le_of_eq heq))
  · right; exact ⟨hgt, h2 (le_of_lt hgt)⟩

theorem hi_ne_of_not_hasInclusion {a b : Bar P} (h : ¬ hasInclusion a b) : a.hi ≠ b.hi := by
  rcases strictUp_or_strictDown_of_not_hasInclusion h with h1 | h2
  · exact ne_of_lt h1.2
  · exact ne_of_gt h2.2

theorem strictUp_of_not_hasInclusion_hi_lt {a b : Bar P}
    (h : ¬ hasInclusion a b) (hlt : a.hi < b.hi) : a.strictUp b := by
  rcases strictUp_or_strictDown_of_not_hasInclusion h with h1 | h2
  · exact h1
  · exact absurd hlt (not_lt_of_gt h2.2)

theorem strictDown_of_not_hasInclusion_hi_gt {a b : Bar P}
    (h : ¬ hasInclusion a b) (hgt : b.hi < a.hi) : a.strictDown b := by
  rcases strictUp_or_strictDown_of_not_hasInclusion h with h1 | h2
  · exact absurd hgt (not_lt_of_gt h1.2)
  · exact h2

theorem isInclusionFree_adj {bars : List (MergedBar P)} (hfree : IsInclusionFree bars)
    {k : Nat} (hk : k + 1 < bars.length) :
    ¬ hasInclusion bars[k].range bars[k + 1].range := by
  unfold IsInclusionFree at hfree
  induction bars generalizing k with
  | nil => simp at hk
  | cons a rest ih =>
    cases rest with
    | nil => simp at hk
    | cons b bs =>
      obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp hfree
      cases k with
      | zero => exact hab
      | succ k' => exact ih htail (by simpa using hk)

/-- `scanFractalsFrom` 完备性：若下标 `k` 处三根判为顶，则该顶分型出现在扫描结果中。 -/
private theorem scanFractalsFrom_mem_top (i : Nat) (bs : List (MergedBar P))
    {k : Nat} (hk : k + 2 < bs.length)
    (hct : classifyTriple bs[k].range bs[k + 1].range bs[k + 2].range = some .top) :
    ⟨i + k, bs[k], bs[k + 1], bs[k + 2], .top, hct⟩ ∈ scanFractalsFrom i bs := by
  match bs with
  | a :: b :: c :: rest =>
    cases k with
    | zero =>
      simp only [scanFractalsFrom] at *
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at hct ⊢
      split
      · simp
      · rename_i hbot; rw [hct] at hbot; contradiction
      · rename_i hnot _; exact absurd hct hnot
    | succ k' =>
      have hk' : k' + 2 < (b :: c :: rest).length := by simpa using hk
      have hct' : classifyTriple (b :: c :: rest)[k'].range (b :: c :: rest)[k' + 1].range
          (b :: c :: rest)[k' + 2].range = some .top := by simpa using hct
      have ih := scanFractalsFrom_mem_top (i + 1) (b :: c :: rest) hk' hct'
      have hpos : i + (k' + 1) = (i + 1) + k' := by omega
      have hmem : (⟨i + (k' + 1), (a :: b :: c :: rest)[k' + 1],
          (a :: b :: c :: rest)[k' + 1 + 1], (a :: b :: c :: rest)[k' + 1 + 2], .top, hct⟩ : LocalFractal P) ∈
          scanFractalsFrom (i + 1) (b :: c :: rest) := by
        simpa [hpos] using ih
      simp only [scanFractalsFrom]
      split
      · exact List.mem_cons_of_mem _ hmem
      · exact List.mem_cons_of_mem _ hmem
      · exact hmem
  | [] | [_] | [_, _] => simp at hk
termination_by bs.length

/-- 有限区间 `(L, R)` 上若某项函数值大于两端，则存在局部最大值下标 `m ∈ (L, R)`。 -/
private theorem exists_argmax_range {α : Type _} [LinearOrder α] (f : Nat → α) :
    ∀ (d L : Nat), 0 < d →
      ∃ m, L < m ∧ m ≤ L + d ∧ ∀ j, L < j → j ≤ L + d → f j ≤ f m
  | 0, _, h => by omega
  | 1, L, _ => ⟨L + 1, by omega, by omega, fun j hj1 hj2 => by have : j = L + 1 := by omega; rw [this]⟩
  | d + 2, L, _ => by
    obtain ⟨m, hm1, hm2, hmax⟩ := exists_argmax_range f (d + 1) L (by omega)
    rcases le_total (f (L + d + 2)) (f m) with hle | hle
    · refine ⟨m, hm1, by omega, fun j hj1 hj2 => ?_⟩
      by_cases hlast : j = L + d + 2
      · rw [hlast]; exact hle
      · exact hmax j hj1 (by omega)
    · refine ⟨L + d + 2, by omega, by omega, fun j hj1 hj2 => ?_⟩
      by_cases hlast : j = L + d + 2
      · rw [hlast]
      · exact le_trans (hmax j hj1 (by omega)) hle

/-- 无包含序列内部高点严格高于两端点时，内部必存在顶分型且极值不低于该高点。 -/
theorem exists_top_between_of_hi_gt {bars : List (MergedBar P)} (hfree : IsInclusionFree bars)
    {L R k : Nat} (hLk : L < k) (hkR : k < R) (hR : R < bars.length)
    (hgtL : bars[L].range.hi < bars[k].range.hi)
    (hgtR : bars[R].range.hi < bars[k].range.hi) :
    ∃ t ∈ scanLocalFractals bars,
      t.kind = .top ∧ L < t.center ∧ t.center < R ∧ bars[k].range.hi ≤ t.extreme := by
  let f : Nat → P := fun j => if h : j < bars.length then bars[j].range.hi else bars[L].range.hi
  obtain ⟨m, hmL, hmR, hmax⟩ := exists_argmax_range f (R - L - 1) L (by omega)
  have hm_lt_R : m < R := by omega
  have hm_lt : m < bars.length := by omega
  have hkm : bars[k].range.hi ≤ bars[m].range.hi := by
    have hk_le := hmax k hLk (by omega)
    simpa [f, show k < bars.length by omega, hm_lt] using hk_le
  have hL_lt_m : bars[L].range.hi < bars[m].range.hi := lt_of_lt_of_le hgtL hkm
  have hR_lt_m : bars[R].range.hi < bars[m].range.hi := lt_of_lt_of_le hgtR hkm
  have hprev_lt : bars[m - 1].range.hi < bars[m].range.hi := by
    by_cases hEq : m - 1 = L
    · simp only [hEq]; exact hL_lt_m
    · have hle : bars[m - 1].range.hi ≤ bars[m].range.hi := by
        have h := hmax (m - 1) (by omega) (by omega)
        simpa [f, show m - 1 < bars.length by omega, hm_lt] using h
      have hne : bars[m - 1].range.hi ≠ bars[m].range.hi := by
        have hadj := isInclusionFree_adj hfree (k := m - 1) (by omega)
        have h1 : m - 1 + 1 = m := by omega
        rw [h1] at hadj
        exact hi_ne_of_not_hasInclusion hadj
      exact lt_of_le_of_ne hle hne
  have hnext_lt : bars[m + 1].range.hi < bars[m].range.hi := by
    by_cases hEq : m + 1 = R
    · simp only [hEq]; exact hR_lt_m
    · have hle : bars[m + 1].range.hi ≤ bars[m].range.hi := by
        have h := hmax (m + 1) (by omega) (by omega)
        simpa [f, show m + 1 < bars.length by omega, hm_lt] using h
      have hne : bars[m].range.hi ≠ bars[m + 1].range.hi :=
        hi_ne_of_not_hasInclusion (isInclusionFree_adj hfree (k := m) (by omega))
      exact lt_of_le_of_ne hle hne.symm
  have hup : bars[m - 1].range.strictUp bars[m].range := by
    have hadj := isInclusionFree_adj hfree (k := m - 1) (by omega)
    have h1 : m - 1 + 1 = m := by omega
    rw [h1] at hadj
    exact strictUp_of_not_hasInclusion_hi_lt hadj hprev_lt
  have hdown : bars[m].range.strictDown bars[m + 1].range :=
    strictDown_of_not_hasInclusion_hi_gt (isInclusionFree_adj hfree (k := m) (by omega)) hnext_lt
  have hnot_up : ¬ bars[m].range.strictUp bars[m + 1].range := fun hc => lt_asymm hc.2 hnext_lt
  have hct : classifyTriple bars[m - 1].range bars[m - 1 + 1].range bars[m - 1 + 2].range = some .top := by
    have h1 : m - 1 + 1 = m := by omega
    have h2 : m - 1 + 2 = m + 1 := by omega
    simp only [h1, h2, classifyTriple, ite_eq_left hup, ite_eq_right hnot_up, ite_eq_left hdown]
  have hmem := scanFractalsFrom_mem_top 0 bars (k := m - 1) (by omega) hct
  refine ⟨⟨0 + (m - 1), bars[m - 1], bars[m - 1 + 1], bars[m - 1 + 2], .top, hct⟩, hmem, rfl, ?_, ?_, ?_⟩
  · simp only [LocalFractal.center]; omega
  · simp only [LocalFractal.center]; omega
  · have h1 : m - 1 + 1 = m := by omega
    simpa [LocalFractal.extreme, h1] using hkm

/-- 对偶推论：无包含序列内部低点严格低于两端点时，内部必存在底分型且极值不高于该低点。 -/
theorem exists_bottom_between_of_lo_lt {bars : List (MergedBar P)} (hfree : IsInclusionFree bars)
    {L R k : Nat} (hLk : L < k) (hkR : k < R) (hR : R < bars.length)
    (hltL : bars[k].range.lo < bars[L].range.lo)
    (hltR : bars[k].range.lo < bars[R].range.lo) :
    ∃ b ∈ scanLocalFractals bars,
      b.kind = .bottom ∧ L < b.center ∧ b.center < R ∧ b.extreme ≤ bars[k].range.lo := by
  have hfreeD : IsInclusionFree (bars.map dualMergedBar) :=
    (isInclusionFree_dualMergedBar_iff bars).mpr hfree
  have hRD : R < (bars.map dualMergedBar).length := by simpa using hR
  have hgtL : (bars.map dualMergedBar)[L].range.hi < (bars.map dualMergedBar)[k].range.hi := by
    simpa [dualMergedBar, dualBar] using hltL
  have hgtR : (bars.map dualMergedBar)[R].range.hi < (bars.map dualMergedBar)[k].range.hi := by
    simpa [dualMergedBar, dualBar] using hltR
  obtain ⟨t, ht_mem, ht_k, htL, htR, ht_ext⟩ :=
    exists_top_between_of_hi_gt hfreeD hLk hkR hRD hgtL hgtR
  rw [scanLocalFractals_dual] at ht_mem
  obtain ⟨b, hb_mem, rfl⟩ := List.mem_map.mp ht_mem
  have hbk : b.kind = .bottom := by
    cases h : b.kind <;> simp [dualLocalFractal, flipKind, h] at ht_k ⊢
  refine ⟨b, hb_mem, hbk, htL, htR, ?_⟩
  rw [dualLocalFractal_extreme] at ht_ext
  simpa [dualMergedBar, dualBar] using ht_ext

/-! ## 第二部分：局部分型范围端点与相邻链传递性质 -/

theorem top_range_hi_eq_extreme {f : LocalFractal P} (hk : f.kind = .top) :
    f.range.hi = f.extreme := by
  have hsh := f.shape
  rw [hk] at hsh
  unfold classifyTriple at hsh
  have h1 : f.left.range.strictUp f.middle.range := by
    by_contra h
    simp only [ite_eq_right h] at hsh
    split at hsh
    · split at hsh <;> (try split at hsh) <;> simp at hsh
    · simp at hsh
  have h2 : f.middle.range.strictDown f.right.range := by
    simp only [ite_eq_left h1] at hsh
    split at hsh
    · simp at hsh
    · by_contra h
      simp [h] at hsh
  have hleft : f.left.range.hi ≤ f.middle.range.hi := le_of_lt h1.2
  have hright : f.right.range.hi ≤ f.middle.range.hi := le_of_lt h2.2
  simp [LocalFractal.range, hullInterval, LocalFractal.extreme, hk,
    max_eq_left hleft, max_eq_left hright]

theorem bottom_range_lo_eq_extreme {f : LocalFractal P} (hk : f.kind = .bottom) :
    f.range.lo = f.extreme := by
  have hsh := f.shape
  rw [hk] at hsh
  unfold classifyTriple at hsh
  have hnot_up : ¬ f.left.range.strictUp f.middle.range := by
    intro h
    simp only [ite_eq_left h] at hsh
    split at hsh
    · simp at hsh
    · split at hsh <;> simp at hsh
  have h1 : f.left.range.strictDown f.middle.range := by
    simp only [ite_eq_right hnot_up] at hsh
    by_contra h
    simp [h] at hsh
  have h2 : f.middle.range.strictUp f.right.range := by
    simp only [ite_eq_right hnot_up, ite_eq_left h1] at hsh
    split at hsh
    · simp at hsh
    · by_contra h
      simp [h] at hsh
  have hleft : f.middle.range.lo ≤ f.left.range.lo := le_of_lt h1.1
  have hright : f.middle.range.lo ≤ f.right.range.lo := le_of_lt h2.1
  simp [LocalFractal.range, hullInterval, LocalFractal.extreme, hk,
    min_eq_left hleft, min_eq_left hright]

/-- 链中任意相邻索引成立 `ValidPenPair`。 -/
theorem isChain_getElem {α : Type _} {R : α → α → Prop} {l : List α} (h : l.IsChain R)
    {k : Nat} (hk : k + 1 < l.length) : R l[k] l[k + 1] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a rest ih =>
    cases rest with
    | nil => simp at hk
    | cons b bs =>
      obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp h
      cases k with
      | zero => exact hab
      | succ k' => exact ih htail (by simpa using hk)

/-- 若全表满足 `IsChain (ValidPenPair r bars)`，则任意 `i < j` 均满足三种间距条件，且极性按奇偶交替。 -/
private theorem chain_trans_spacings {r : PenRule} {bars : List (MergedBar P)}
    {vs : List (LocalFractal P)} (hch : vs.IsChain (ValidPenPair r bars)) :
    ∀ {i j : Nat} (hi : i < j) (hj : j < vs.length),
      vs[i].first + 3 ≤ vs[j].first ∧
      vs[i].center + r.minMergedSpan ≤ vs[j].center ∧
      vs[i].extremeAt + 1 + r.minRawSpan ≤ vs[j].extremeAt ∧
      (vs[i].kind = vs[j].kind ↔ i % 2 = j % 2) := by
  intro i j hi hj
  obtain ⟨d, rfl⟩ : ∃ d, j = i + 1 + d := ⟨j - i - 1, by omega⟩
  induction d with
  | zero =>
    have hstep := isChain_getElem hch (k := i) (by omega)
    refine ⟨by simpa using hstep.2.1, by simpa using hstep.2.2.1, by simpa using hstep.2.2.2.1, ?_⟩
    have hne : vs[i].kind ≠ vs[i + 1].kind := hstep.1
    have hmod : i % 2 ≠ (i + 1) % 2 := by omega
    simp [hne, hmod]
  | succ d ih =>
    have hprev := ih (by omega) (by omega)
    have hstep := isChain_getElem hch (k := i + 1 + d) (by omega)
    have hf1 : vs[i].first + 3 ≤ vs[i + 1 + d + 1].first := by
      have := hprev.1; have := hstep.2.1; omega
    have hc1 : vs[i].center + r.minMergedSpan ≤ vs[i + 1 + d + 1].center := by
      have := hprev.2.1; have := hstep.2.2.1; omega
    have he1 : vs[i].extremeAt + 1 + r.minRawSpan ≤ vs[i + 1 + d + 1].extremeAt := by
      have := hprev.2.2.1; have := hstep.2.2.2.1; omega
    have hkind : vs[i].kind = vs[i + 1 + d + 1].kind ↔ i % 2 = (i + 1 + d + 1) % 2 := by
      have h1 := hprev.2.2.2
      have h2 := hstep.1
      cases hk1 : vs[i].kind <;> cases hk2 : vs[i + 1 + d].kind <;> cases hk3 : vs[i + 1 + d + 1].kind <;>
        simp [hk1, hk2, hk3] at h1 h2 ⊢ <;> omega
    exact ⟨hf1, hc1, he1, hkind⟩

/-! ## 第三部分：核心细分引理（同时覆盖 `requireDisjointFractal = false` 与 `true`） -/

/-- 在有限列表中找满足谓词的最大值下标。 -/
private theorem exists_max_idx_in_range {vs : List (LocalFractal P)}
    {lo hi : Nat} (hhi : hi < vs.length) (k : FractalKind)
    (hex : ∃ t, lo < t ∧ t < hi ∧ vs[t]'(by omega) |>.kind = k) :
    ∃ p, lo < p ∧ p < hi ∧ (vs[p]'(by omega)).kind = k ∧
      ∀ t (ht1 : lo < t) (ht2 : t < hi), (vs[t]'(by omega)).kind = k →
        (vs[t]'(by omega)).extreme ≤ (vs[p]'(by omega)).extreme := by
  obtain ⟨d, hd⟩ : ∃ d, hi = lo + d := ⟨hi - lo, by omega⟩
  revert hi hex
  induction d with
  | zero =>
    intro hi _ _ ⟨t, ht1, ht2, _⟩; omega
  | succ d ih =>
    intro hi hhi hd hex
    by_cases hlast : (vs[lo + d]'(by omega)).kind = k ∧ lo < lo + d
    · by_cases hprev : ∃ t, lo < t ∧ t < lo + d ∧ (vs[t]'(by omega)).kind = k
      · obtain ⟨p, hp1, hp2, hpk, hpmax⟩ := ih (hi := lo + d) (by omega) rfl hprev
        rcases le_total (vs[lo + d]'(by omega)).extreme (vs[p]'(by omega)).extreme with hle | hle
        · refine ⟨p, hp1, by omega, hpk, fun t ht1 ht2 htk => ?_⟩
          by_cases hteq : t = lo + d
          · subst hteq; exact hle
          · exact hpmax t ht1 (by omega) htk
        · refine ⟨lo + d, hlast.2, by omega, hlast.1, fun t ht1 ht2 htk => ?_⟩
          by_cases hteq : t = lo + d
          · subst hteq; exact le_refl _
          · exact le_trans (hpmax t ht1 (by omega) htk) hle
      · refine ⟨lo + d, hlast.2, by omega, hlast.1, fun t ht1 ht2 htk => ?_⟩
        by_cases hteq : t = lo + d
        · subst hteq; exact le_refl _
        · exact absurd ⟨t, ht1, by omega, htk⟩ hprev
    · have hprev : ∃ t, lo < t ∧ t < lo + d ∧ (vs[t]'(by omega)).kind = k := by
        obtain ⟨t, ht1, ht2, htk⟩ := hex
        by_cases hteq : t = lo + d
        · subst hteq; exact absurd ⟨htk, ht1⟩ hlast
        · exact ⟨t, ht1, by omega, htk⟩
      obtain ⟨p, hp1, hp2, hpk, hpmax⟩ := ih (hi := lo + d) (by omega) rfl hprev
      refine ⟨p, hp1, by omega, hpk, fun t ht1 ht2 htk => ?_⟩
      by_cases hteq : t = lo + d
      · subst hteq; exact absurd ⟨htk, ht1⟩ hlast
      · exact hpmax t ht1 (by omega) htk

private theorem exists_min_idx_in_range {vs : List (LocalFractal P)}
    {lo hi : Nat} (hhi : hi < vs.length) (k : FractalKind)
    (hex : ∃ t, lo < t ∧ t < hi ∧ (vs[t]'(by omega)).kind = k) :
    ∃ q, lo < q ∧ q < hi ∧ (vs[q]'(by omega)).kind = k ∧
      ∀ t (ht1 : lo < t) (ht2 : t < hi), (vs[t]'(by omega)).kind = k →
        (vs[q]'(by omega)).extreme ≤ (vs[t]'(by omega)).extreme := by
  let vsD := vs.map dualLocalFractal
  have hhiD : hi < vsD.length := by simpa [vsD] using hhi
  have hexD : ∃ t, lo < t ∧ t < hi ∧ (vsD[t]'(by omega)).kind = flipKind k := by
    obtain ⟨t, ht1, ht2, htk⟩ := hex
    exact ⟨t, ht1, ht2, by simp [vsD, dualLocalFractal, htk]⟩
  obtain ⟨q, hq1, hq2, hqk, hqmax⟩ := exists_max_idx_in_range hhiD (flipKind k) hexD
  have hqk' : (vs[q]'(by omega)).kind = k := by
    simp only [vsD, List.getElem_map, dualLocalFractal] at hqk
    cases h1 : (vs[q]'(by omega)).kind <;> cases k <;> simp [flipKind, h1] at hqk ⊢
  refine ⟨q, hq1, hq2, hqk', fun t ht1 ht2 htk => ?_⟩
  have htkD : (vsD[t]'(by omega)).kind = flipKind k := by simp [vsD, dualLocalFractal, htk]
  have hleD := hqmax t ht1 ht2 htkD
  simpa [vsD, dualLocalFractal_extreme] using hleD

/-- 由 `ValidPenPair` 包络提取中间某根的上下界。 -/
private theorem validPenPair_env_at {r : PenRule} {bars : List (MergedBar P)}
    {a b : LocalFractal P} (hvp : ValidPenPair r bars a b)
    {c : Nat} (hc1 : a.center ≤ c) (hc2 : c ≤ b.center) (hc_len : c < bars.length) :
    min a.extreme b.extreme ≤ bars[c].range.lo ∧ bars[c].range.hi ≤ max a.extreme b.extreme := by
  have hmem : bars[c] ∈ (bars.drop a.center).take (b.center - a.center + 1) := by
    have hidx : c - a.center < b.center - a.center + 1 := by omega
    have hget : ((bars.drop a.center).take (b.center - a.center + 1))[c - a.center]? = some bars[c] := by
      rw [List.getElem?_take_of_lt hidx, List.getElem?_drop]
      have hadd : a.center + (c - a.center) = c := by omega
      rw [hadd, List.getElem?_eq_getElem hc_len]
    exact List.mem_of_getElem? hget
  have hbound := List.all_eq_true.mp hvp.2.2.2.2.2.2 bars[c] hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbound
  exact hbound

/-- 由 `ValidPenPair` 与 `a.kind = .bottom` 得 `a.extreme < b.extreme`。 -/
private theorem extreme_lt_of_validPenPair_bottom {r : PenRule} {bars : List (MergedBar P)}
    {a b : LocalFractal P} (hvp : ValidPenPair r bars a b) (ha : a.kind = .bottom) :
    a.extreme < b.extreme := by
  have hb : b.kind = .top := by
    cases h : b.kind
    · rfl
    · exact absurd (ha.trans h.symm) hvp.1
  have hmid := hvp.2.2.2.2.1
  simp only [ha, ↓reduceIte, Bar.strictUp] at hmid
  simp only [LocalFractal.extreme, ha, hb]
  exact lt_of_lt_of_le hmid.1 b.middle.range.ordered

/-- 辅助：验证 `((bars.drop a.center).take (b.center - a.center + 1)).all ... = true`。 -/
private theorem env_all_of_forall {bars : List (MergedBar P)} {a b : LocalFractal P}
    (h : ∀ k, a.center ≤ k → k ≤ b.center → (hk : k < bars.length) →
      min a.extreme b.extreme ≤ bars[k].range.lo ∧ bars[k].range.hi ≤ max a.extreme b.extreme) :
    ((bars.drop a.center).take (b.center - a.center + 1)).all
      (fun k => min a.extreme b.extreme ≤ k.range.lo && k.range.hi ≤ max a.extreme b.extreme) = true := by
  rw [List.all_eq_true]
  intro bar hbar
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hbar
  have hlen_take : ((bars.drop a.center).take (b.center - a.center + 1)).length ≤ b.center - a.center + 1 :=
    List.length_take_le _ _
  have hlen_drop : ((bars.drop a.center).take (b.center - a.center + 1)).length ≤ bars.length - a.center := by
    calc ((bars.drop a.center).take (b.center - a.center + 1)).length
        ≤ (bars.drop a.center).length := List.length_take_le' _ _
      _ = bars.length - a.center := List.length_drop
  have hidx_lt_span : idx < b.center - a.center + 1 := by omega
  have hpos_lt : a.center + idx < bars.length := by omega
  have hbar_eq : bars[a.center + idx] = bar := by
    rw [List.getElem_take, List.getElem_drop] at hget
    exact hget
  rw [← hbar_eq]
  have hb := h (a.center + idx) (by omega) (by omega) hpos_lt
  simp [hb.1, hb.2]

/-- 核心细分引理（底起顶终，对任意 `r : PenRule` 均成立）：
若无包含且全表相邻两两成笔，则跨越至少两个中间分型的合法笔 `v_i → v_j` 必可在内部细分为三段合法笔。 -/
private theorem exists_subdiv_bottom {r : PenRule} {bars : List (MergedBar P)}
    (hfree : IsInclusionFree bars)
    (hch : (scanLocalFractals bars).IsChain (ValidPenPair r bars))
    {i j : Nat} (hij : i + 3 ≤ j) (hj : j < (scanLocalFractals bars).length)
    (hi_bot : (scanLocalFractals bars)[i].kind = .bottom)
    (hvp_ij : ValidPenPair r bars (scanLocalFractals bars)[i] (scanLocalFractals bars)[j]) :
    ∃ x ∈ (scanLocalFractals bars).filter (fun z => (scanLocalFractals bars)[i].first < z.first && z.first < (scanLocalFractals bars)[j].first),
      ValidPenPair r bars (scanLocalFractals bars)[i] x ∧
      ∃ y ∈ (scanLocalFractals bars).filter (fun z => (scanLocalFractals bars)[i].first < z.first && z.first < (scanLocalFractals bars)[j].first),
        ValidPenPair r bars x y ∧ ValidPenPair r bars y (scanLocalFractals bars)[j] := by
  let vs := scanLocalFractals bars
  have hj_top : vs[j].kind = .top := by
    cases h : vs[j].kind
    · rfl
    · exact absurd (hi_bot.trans h.symm) hvp_ij.1
  have hparity_ij : i % 2 ≠ j % 2 := by
    have h := (chain_trans_spacings hch (i := i) (j := j) (by omega) hj).2.2.2
    intro heq
    have hk := h.mpr heq
    rw [hi_bot, hj_top] at hk
    contradiction
  have hkind_of_mod : ∀ t (ht : t < vs.length),
      (t % 2 = i % 2 → vs[t].kind = .bottom) ∧ (t % 2 ≠ i % 2 → vs[t].kind = .top) := by
    intro t ht
    by_cases hti : t = i
    · subst hti; exact ⟨fun _ => hi_bot, fun h => absurd rfl h⟩
    · have hiff : vs[i].kind = vs[t].kind ↔ i % 2 = t % 2 := by
        rcases lt_or_gt_of_ne hti with hlt | hgt
        · exact (chain_trans_spacings hch hlt (by omega)).2.2.2.symm.trans (by
            have h1 := (chain_trans_spacings hch hlt (by omega)).2.2.2
            exact ⟨fun he => h1.mp he.symm |>.symm, fun hm => (h1.mpr hm.symm).symm⟩)
        · exact (chain_trans_spacings hch hgt ht).2.2.2
      constructor
      · intro hm
        have := hiff.mpr hm.symm
        rw [hi_bot] at this; exact this.symm
      · intro hm
        cases htk : vs[t].kind
        · rfl
        · exfalso; apply hm
          have := hiff.mp (hi_bot.trans htk.symm)
          exact this.symm
  -- 1. 取 (i, j) 内极值最高的顶 p
  have hex_top : ∃ t, i < t ∧ t < j ∧ (vs[t]'(by omega)).kind = .top :=
    ⟨i + 1, by omega, by omega, (hkind_of_mod (i + 1) (by omega)).2 (by omega)⟩
  obtain ⟨p, hp1, hp2, hp_top, hp_max⟩ := exists_max_idx_in_range hj .top hex_top
  -- 2. 取 (p, j) 内极值最低的底 q
  have hex_bot : ∃ t, p < t ∧ t < j ∧ (vs[t]'(by omega)).kind = .bottom :=
    ⟨j - 1, by
      have hp_mod : p % 2 ≠ i % 2 := by
        intro hm; have := (hkind_of_mod p (by omega)).1 hm; rw [hp_top] at this; contradiction
      omega, by omega, (hkind_of_mod (j - 1) (by omega)).1 (by omega)⟩
  obtain ⟨q, hq1, hq2, hq_bot, hq_min⟩ := exists_min_idx_in_range hj .bottom hex_bot
  -- 辅助：每个分型中心在 bars 内且 middle = bars[center]
  have hbar_at : ∀ t (ht : t < vs.length), vs[t].center < bars.length ∧
      bars[vs[t].center]'(by
        have hget := (scanLocalFractals_bars_getElem? bars (List.getElem_mem ht)).2.1
        exact (List.getElem?_eq_some_iff.mp hget).1) = vs[t].middle := by
    intro t ht
    have hget := (scanLocalFractals_bars_getElem? bars (List.getElem_mem ht)).2.1
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hget
    exact ⟨hlt, heq⟩
  have hcenter_lt : ∀ t (ht : t < vs.length), vs[t].center < bars.length :=
    fun t ht => (hbar_at t ht).1
  have hmiddle_eq : ∀ t (ht : t < vs.length), bars[vs[t].center]'(hcenter_lt t ht) = vs[t].middle :=
    fun t ht => (hbar_at t ht).2
  have hmono_first : ∀ {u v : Nat}, u < v → (hv : v < vs.length) → vs[u].first < vs[v].first := by
    intro u v huv hv
    have := (chain_trans_spacings hch huv hv).1
    omega
  have hmono_center : ∀ {u v : Nat}, u < v → (hv : v < vs.length) → vs[u].center < vs[v].center := by
    intro u v huv hv
    have := hmono_first huv hv
    simp only [LocalFractal.center]; omega
  -- 关键性质：对 (i, j) 内任意顶 t，其极值 ≤ vs[p].extreme
  have htop_le_p : ∀ f ∈ vs, vs[i].center < f.center → f.center < vs[j].center → f.kind = .top →
      f.extreme ≤ vs[p].extreme := by
    intro f hf hfc1 hfc2 hfk
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hf
    have ht1 : i < t := by
      by_contra hle; push_neg at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · omega
      · have := hmono_center hlt (by omega); omega
    have ht2 : t < j := by
      by_contra hle; push_neg at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · omega
      · have := hmono_center hlt ht; omega
    exact hp_max t ht1 ht2 hfk
  -- 对 (p, j) 内任意底 t，vs[q].extreme ≤ 其极值
  have hbot_ge_q : ∀ f ∈ vs, vs[p].center < f.center → f.center < vs[j].center → f.kind = .bottom →
      vs[q].extreme ≤ f.extreme := by
    intro f hf hfc1 hfc2 hfk
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hf
    have ht1 : p < t := by
      by_contra hle; push_neg at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · omega
      · have := hmono_center hlt (by omega); omega
    have ht2 : t < j := by
      by_contra hle; push_neg at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · omega
      · have := hmono_center hlt ht; omega
    exact hq_min t ht1 ht2 hfk
  -- 预备：hvp_ij 的两端极值顺序
  have hij_ext : vs[i].extreme < vs[j].extreme := extreme_lt_of_validPenPair_bottom hvp_ij hi_bot
  have hmin_ij : min vs[i].extreme vs[j].extreme = vs[i].extreme := min_eq_left (le_of_lt hij_ext)
  have hmax_ij : max vs[i].extreme vs[j].extreme = vs[j].extreme := max_eq_right (le_of_lt hij_ext)
  -- 预备：三个关键相邻边
  have hstep_i : ValidPenPair r bars vs[i] vs[i + 1] := isChain_getElem hch (k := i) (by omega)
  have hstep_p_prev : ValidPenPair r bars vs[p - 1] vs[p] := by
    have h := isChain_getElem hch (k := p - 1) (by omega)
    have h1 : p - 1 + 1 = p := by omega
    simpa [h1] using h
  have hstep_p_next : ValidPenPair r bars vs[p] vs[p + 1] := isChain_getElem hch (k := p) (by omega)
  have hstep_q_prev : ValidPenPair r bars vs[q - 1] vs[q] := by
    have h := isChain_getElem hch (k := q - 1) (by omega)
    have h1 : q - 1 + 1 = q := by omega
    simpa [h1] using h
  have hstep_q_next : ValidPenPair r bars vs[q] vs[q + 1] := isChain_getElem hch (k := q) (by omega)
  have hstep_j : ValidPenPair r bars vs[j - 1] vs[j] := by
    have h := isChain_getElem hch (k := j - 1) (by omega)
    have h1 : j - 1 + 1 = j := by omega
    simpa [h1] using h
  -- 极性记录
  have hi1_top : vs[i + 1].kind = .top := (hkind_of_mod (i + 1) (by omega)).2 (by omega)
  have hp_prev_bot : vs[p - 1].kind = .bottom := by
    cases h : vs[p - 1].kind
    · exact absurd (h.trans hp_top.symm) hstep_p_prev.1
    · rfl
  have hp_next_bot : vs[p + 1].kind = .bottom := by
    cases h : vs[p + 1].kind
    · exact absurd (hp_top.trans h.symm) hstep_p_next.1
    · rfl
  have hq_prev_top : vs[q - 1].kind = .top := by
    cases h : vs[q - 1].kind
    · rfl
    · exact absurd (h.trans hq_bot.symm) hstep_q_prev.1
  have hq_next_top : vs[q + 1].kind = .top := by
    cases h : vs[q + 1].kind
    · rfl
    · exact absurd (hq_bot.trans h.symm) hstep_q_next.1
  have hj_prev_bot : vs[j - 1].kind = .bottom := by
    cases h : vs[j - 1].kind
    · exact absurd (h.trans hj_top.symm) hstep_j.1
    · rfl
  -- (A) 证明 ValidPenPair r bars vs[i] vs[p]
  have hvp_ip : ValidPenPair r bars vs[i] vs[p] := by
    by_cases hpi : p = i + 1
    · simpa [hpi] using hstep_i
    · have hsp := chain_trans_spacings hch hp1 (by omega)
      have hp_prev_in : vs[i].center ≤ vs[p - 1].center ∧ vs[p - 1].center ≤ vs[j].center :=
        ⟨le_of_lt (hmono_center (by omega) (by omega)), le_of_lt (hmono_center (by omega) hj)⟩
      have hp_prev_env := validPenPair_env_at hvp_ij hp_prev_in.1 hp_prev_in.2 (hcenter_lt (p - 1) (by omega))
      rw [hmin_ij, hmiddle_eq (p - 1) (by omega)] at hp_prev_env
      have hmid_ip : vs[i].middle.range.strictUp vs[p].middle.range := by
        have hm1 := hstep_p_prev.2.2.2.2.1
        simp only [hp_prev_bot, ↓reduceIte, Bar.strictUp] at hm1
        have hm2 := hstep_i.2.2.2.2.1
        simp only [hi_bot, ↓reduceIte, Bar.strictUp] at hm2
        have hi1_le_p : vs[i + 1].extreme ≤ vs[p].extreme := hp_max (i + 1) (by omega) (by omega) hi1_top
        simp only [LocalFractal.extreme, hi_bot, hi1_top, hp_top] at hp_prev_env hi1_le_p
        exact ⟨lt_of_le_of_lt hp_prev_env.1 hm1.1, lt_of_lt_of_le hm2.2 hi1_le_p⟩
      have hdisj_ip : r.requireDisjointFractal = true → vs[i].range.strictUp vs[p].range := by
        intro hreq
        have hd1 := hstep_p_prev.2.2.2.2.2.1 hreq
        simp only [hp_prev_bot, ↓reduceIte, Bar.strictUp] at hd1
        have hd2 := hstep_i.2.2.2.2.2.1 hreq
        simp only [hi_bot, ↓reduceIte, Bar.strictUp] at hd2
        have hi1_le_p : vs[i + 1].extreme ≤ vs[p].extreme := hp_max (i + 1) (by omega) (by omega) hi1_top
        have hr_i_lo : vs[i].range.lo = vs[i].extreme := bottom_range_lo_eq_extreme hi_bot
        have hr_prev_lo : vs[p - 1].range.lo = vs[p - 1].extreme := bottom_range_lo_eq_extreme hp_prev_bot
        have hr_i1_hi : vs[i + 1].range.hi = vs[i + 1].extreme := top_range_hi_eq_extreme hi1_top
        have hr_p_hi : vs[p].range.hi = vs[p].extreme := top_range_hi_eq_extreme hp_top
        have hlo_le : vs[i].extreme ≤ vs[p - 1].extreme := by
          simpa [LocalFractal.extreme, hp_prev_bot] using hp_prev_env.1
        exact ⟨by rw [hr_i_lo]; exact lt_of_le_of_lt hlo_le (by rw [← hr_prev_lo]; exact hd1.1),
               by rw [hr_p_hi]; exact lt_of_lt_of_le (by rw [← hr_i1_hi]; exact hd2.2) hi1_le_p⟩
      have hip_ext : vs[i].extreme < vs[p].extreme := by
        simp only [LocalFractal.extreme, hi_bot, hp_top]
        exact lt_of_lt_of_le hmid_ip.1 vs[p].middle.range.ordered
      have henv_ip : ((bars.drop vs[i].center).take (vs[p].center - vs[i].center + 1)).all
          (fun k => min vs[i].extreme vs[p].extreme ≤ k.range.lo &&
            k.range.hi ≤ max vs[i].extreme vs[p].extreme) = true := by
        apply env_all_of_forall
        intro k hk1 hk2 hk_len
        have hk_ij := validPenPair_env_at hvp_ij hk1
          (le_trans hk2 (le_of_lt (hmono_center hp2 hj))) hk_len
        rw [hmin_ij] at hk_ij
        rw [min_eq_left (le_of_lt hip_ext), max_eq_right (le_of_lt hip_ext)]
        refine ⟨hk_ij.1, ?_⟩
        by_contra hgt
        have hlt : vs[p].extreme < bars[k].range.hi := not_le.mp hgt
        have hk_ne_i : k ≠ vs[i].center := by
          intro heq; subst heq
          rw [hmiddle_eq i (by omega)] at hlt
          have : vs[i].middle.range.hi < vs[p].extreme := by simpa [LocalFractal.extreme, hp_top] using hmid_ip.2
          exact lt_asymm hlt this
        have hk_ne_p : k ≠ vs[p].center := by
          intro heq; subst heq
          rw [hmiddle_eq p (by omega)] at hlt
          simp [LocalFractal.extreme, hp_top] at hlt
        have hgtL : bars[vs[i].center].range.hi < bars[k].range.hi := by
          rw [hmiddle_eq i (by omega)]
          exact lt_trans (by simpa [LocalFractal.extreme, hp_top] using hmid_ip.2) hlt
        have hgtR : bars[vs[p].center].range.hi < bars[k].range.hi := by
          rw [hmiddle_eq p (by omega)]
          simpa [LocalFractal.extreme, hp_top] using hlt
        obtain ⟨t, ht_mem, ht_k, htL, htR, ht_ext⟩ :=
          exists_top_between_of_hi_gt hfree (by omega) (by omega) (hcenter_lt p (by omega)) hgtL hgtR
        have ht_le := htop_le_p t ht_mem htL (lt_trans htR (hmono_center hp2 hj)) ht_k
        exact not_lt_of_ge (le_trans ht_ext ht_le) hlt
      exact ⟨by rw [hi_bot, hp_top]; simp, hsp.1, hsp.2.1, hsp.2.2.1,
        by simp only [hi_bot, ↓reduceIte]; exact hmid_ip,
        fun hreq => by simp only [hi_bot, ↓reduceIte]; exact hdisj_ip hreq,
        henv_ip⟩
  -- (B) 证明 ValidPenPair r bars vs[p] vs[q]
  have hvp_pq : ValidPenPair r bars vs[p] vs[q] := by
    by_cases hqp : q = p + 1
    · simpa [hqp] using hstep_p_next
    · have hsp := chain_trans_spacings hch hq1 (by omega)
      have hmid_pq : vs[q].middle.range.strictUp vs[p].middle.range := by
        have hm1 := hstep_p_next.2.2.2.2.1
        simp only [hp_top, reduceCtorEq, ↓reduceIte, Bar.strictUp] at hm1
        have hm2 := hstep_q_prev.2.2.2.2.1
        simp only [hq_prev_top, reduceCtorEq, ↓reduceIte, Bar.strictUp] at hm2
        have hq_le_p1 : vs[q].extreme ≤ vs[p + 1].extreme := hq_min (p + 1) (by omega) (by omega) hp_next_bot
        have hq1_le_p : vs[q - 1].extreme ≤ vs[p].extreme := hp_max (q - 1) (by omega) (by omega) hq_prev_top
        simp only [LocalFractal.extreme, hp_top, hq_bot, hp_next_bot, hq_prev_top] at hq_le_p1 hq1_le_p
        exact ⟨lt_of_le_of_lt hq_le_p1 hm1.1, lt_of_lt_of_le hm2.2 hq1_le_p⟩
      have hdisj_pq : r.requireDisjointFractal = true → vs[q].range.strictUp vs[p].range := by
        intro hreq
        have hd1 := hstep_p_next.2.2.2.2.2.1 hreq
        simp only [hp_top, reduceCtorEq, ↓reduceIte, Bar.strictUp] at hd1
        have hd2 := hstep_q_prev.2.2.2.2.2.1 hreq
        simp only [hq_prev_top, reduceCtorEq, ↓reduceIte, Bar.strictUp] at hd2
        have hq_le_p1 : vs[q].extreme ≤ vs[p + 1].extreme := hq_min (p + 1) (by omega) (by omega) hp_next_bot
        have hq1_le_p : vs[q - 1].extreme ≤ vs[p].extreme := hp_max (q - 1) (by omega) (by omega) hq_prev_top
        have hr_q_lo : vs[q].range.lo = vs[q].extreme := bottom_range_lo_eq_extreme hq_bot
        have hr_p1_lo : vs[p + 1].range.lo = vs[p + 1].extreme := bottom_range_lo_eq_extreme hp_next_bot
        have hr_q1_hi : vs[q - 1].range.hi = vs[q - 1].extreme := top_range_hi_eq_extreme hq_prev_top
        have hr_p_hi : vs[p].range.hi = vs[p].extreme := top_range_hi_eq_extreme hp_top
        exact ⟨by rw [hr_q_lo]; exact lt_of_le_of_lt hq_le_p1 (by rw [← hr_p1_lo]; exact hd1.1),
               by rw [hr_p_hi]; exact lt_of_lt_of_le (by rw [← hr_q1_hi]; exact hd2.2) hq1_le_p⟩
      have hpq_ext : vs[q].extreme < vs[p].extreme := by
        simp only [LocalFractal.extreme, hp_top, hq_bot]
        exact lt_of_lt_of_le hmid_pq.1 vs[p].middle.range.ordered
      have henv_pq : ((bars.drop vs[p].center).take (vs[q].center - vs[p].center + 1)).all
          (fun k => min vs[p].extreme vs[q].extreme ≤ k.range.lo &&
            k.range.hi ≤ max vs[p].extreme vs[q].extreme) = true := by
        apply env_all_of_forall
        intro k hk1 hk2 hk_len
        rw [min_eq_right (le_of_lt hpq_ext), max_eq_left (le_of_lt hpq_ext)]
        constructor
        · by_contra hlt_q
          have hlt : bars[k].range.lo < vs[q].extreme := not_le.mp hlt_q
          have hk_ne_p : k ≠ vs[p].center := by
            intro heq; subst heq
            rw [hmiddle_eq p (by omega)] at hlt
            have : vs[q].extreme < vs[p].middle.range.lo := by simpa [LocalFractal.extreme, hq_bot] using hmid_pq.1
            exact lt_asymm hlt this
          have hk_ne_q : k ≠ vs[q].center := by
            intro heq; subst heq
            rw [hmiddle_eq q (by omega)] at hlt
            simp [LocalFractal.extreme, hq_bot] at hlt
          have hltL : bars[k].range.lo < bars[vs[p].center].range.lo := by
            rw [hmiddle_eq p (by omega)]
            exact lt_trans hlt (by simpa [LocalFractal.extreme, hq_bot] using hmid_pq.1)
          have hltR : bars[k].range.lo < bars[vs[q].center].range.lo := by
            rw [hmiddle_eq q (by omega)]
            simpa [LocalFractal.extreme, hq_bot] using hlt
          obtain ⟨b, hb_mem, hb_k, hbL, hbR, hb_ext⟩ :=
            exists_bottom_between_of_lo_lt hfree (by omega) (by omega) (hcenter_lt q (by omega)) hltL hltR
          have hb_ge := hbot_ge_q b hb_mem hbL (lt_trans hbR (hmono_center hq2 hj)) hb_k
          exact not_lt_of_ge (le_trans hb_ge hb_ext) hlt
        · by_contra hgt_p
          have hlt : vs[p].extreme < bars[k].range.hi := not_le.mp hgt_p
          have hk_ne_p : k ≠ vs[p].center := by
            intro heq; subst heq
            rw [hmiddle_eq p (by omega)] at hlt
            simp [LocalFractal.extreme, hp_top] at hlt
          have hk_ne_q : k ≠ vs[q].center := by
            intro heq; subst heq
            rw [hmiddle_eq q (by omega)] at hlt
            have : vs[q].middle.range.hi < vs[p].extreme := by simpa [LocalFractal.extreme, hp_top] using hmid_pq.2
            exact lt_asymm hlt this
          have hgtL : bars[vs[p].center].range.hi < bars[k].range.hi := by
            rw [hmiddle_eq p (by omega)]
            simpa [LocalFractal.extreme, hp_top] using hlt
          have hgtR : bars[vs[q].center].range.hi < bars[k].range.hi := by
            rw [hmiddle_eq q (by omega)]
            exact lt_trans (by simpa [LocalFractal.extreme, hp_top] using hmid_pq.2) hlt
          obtain ⟨t, ht_mem, ht_k, htL, htR, ht_ext⟩ :=
            exists_top_between_of_hi_gt hfree (by omega) (by omega) (hcenter_lt q (by omega)) hgtL hgtR
          have ht_le := htop_le_p t ht_mem (lt_trans (hmono_center hp1 (by omega)) htL)
            (lt_trans htR (hmono_center hq2 hj)) ht_k
          exact not_lt_of_ge (le_trans ht_ext ht_le) hlt
      exact ⟨by rw [hp_top, hq_bot]; simp, hsp.1, hsp.2.1, hsp.2.2.1,
        by simp only [hp_top, reduceCtorEq, ↓reduceIte]; exact hmid_pq,
        fun hreq => by simp only [hp_top, reduceCtorEq, ↓reduceIte]; exact hdisj_pq hreq,
        henv_pq⟩
  -- (C) 证明 ValidPenPair r bars vs[q] vs[j]
  have hvp_qj : ValidPenPair r bars vs[q] vs[j] := by
    by_cases hqj : q + 1 = j
    · have h : q = j - 1 := by omega
      simpa [h] using hstep_j
    · have hsp := chain_trans_spacings hch hq2 hj
      have hq_next_in : vs[i].center ≤ vs[q + 1].center ∧ vs[q + 1].center ≤ vs[j].center :=
        ⟨le_of_lt (hmono_center (by omega) (by omega)), le_of_lt (hmono_center (by omega) hj)⟩
      have hq_next_env := validPenPair_env_at hvp_ij hq_next_in.1 hq_next_in.2 (hcenter_lt (q + 1) (by omega))
      rw [hmax_ij, hmiddle_eq (q + 1) (by omega)] at hq_next_env
      have hmid_qj : vs[q].middle.range.strictUp vs[j].middle.range := by
        have hm1 := hstep_j.2.2.2.2.1
        simp only [hj_prev_bot, ↓reduceIte, Bar.strictUp] at hm1
        have hm2 := hstep_q_next.2.2.2.2.1
        simp only [hq_bot, ↓reduceIte, Bar.strictUp] at hm2
        have hq_le_j1 : vs[q].extreme ≤ vs[j - 1].extreme := hq_min (j - 1) (by omega) (by omega) hj_prev_bot
        simp only [LocalFractal.extreme, hq_bot, hj_prev_bot, hj_top] at hq_le_j1 hq_next_env
        exact ⟨lt_of_le_of_lt hq_le_j1 hm1.1, lt_of_lt_of_le hm2.2 hq_next_env.2⟩
      have hdisj_qj : r.requireDisjointFractal = true → vs[q].range.strictUp vs[j].range := by
        intro hreq
        have hd1 := hstep_j.2.2.2.2.2.1 hreq
        simp only [hj_prev_bot, ↓reduceIte, Bar.strictUp] at hd1
        have hd2 := hstep_q_next.2.2.2.2.2.1 hreq
        simp only [hq_bot, ↓reduceIte, Bar.strictUp] at hd2
        have hq_le_j1 : vs[q].extreme ≤ vs[j - 1].extreme := hq_min (j - 1) (by omega) (by omega) hj_prev_bot
        have hr_q_lo : vs[q].range.lo = vs[q].extreme := bottom_range_lo_eq_extreme hq_bot
        have hr_j1_lo : vs[j - 1].range.lo = vs[j - 1].extreme := bottom_range_lo_eq_extreme hj_prev_bot
        have hr_qn_hi : vs[q + 1].range.hi = vs[q + 1].extreme := top_range_hi_eq_extreme hq_next_top
        have hr_j_hi : vs[j].range.hi = vs[j].extreme := top_range_hi_eq_extreme hj_top
        have hhi_le : vs[q + 1].extreme ≤ vs[j].extreme := by
          simpa [LocalFractal.extreme, hq_next_top] using hq_next_env.2
        exact ⟨by rw [hr_q_lo]; exact lt_of_le_of_lt hq_le_j1 (by rw [← hr_j1_lo]; exact hd1.1),
               by rw [hr_j_hi]; exact lt_of_lt_of_le (by rw [← hr_qn_hi]; exact hd2.2) hhi_le⟩
      have hqj_ext : vs[q].extreme < vs[j].extreme := by
        simp only [LocalFractal.extreme, hq_bot, hj_top]
        exact lt_of_lt_of_le hmid_qj.1 vs[j].middle.range.ordered
      have henv_qj : ((bars.drop vs[q].center).take (vs[j].center - vs[q].center + 1)).all
          (fun k => min vs[q].extreme vs[j].extreme ≤ k.range.lo &&
            k.range.hi ≤ max vs[q].extreme vs[j].extreme) = true := by
        apply env_all_of_forall
        intro k hk1 hk2 hk_len
        have hk_ij := validPenPair_env_at hvp_ij
          (le_trans (le_of_lt (hmono_center (by omega) (by omega))) hk1) hk2 hk_len
        rw [hmax_ij] at hk_ij
        rw [min_eq_left (le_of_lt hqj_ext), max_eq_right (le_of_lt hqj_ext)]
        refine ⟨?_, hk_ij.2⟩
        by_contra hlt_q
        have hlt : bars[k].range.lo < vs[q].extreme := not_le.mp hlt_q
        have hk_ne_q : k ≠ vs[q].center := by
          intro heq; subst heq
          rw [hmiddle_eq q (by omega)] at hlt
          simp [LocalFractal.extreme, hq_bot] at hlt
        have hk_ne_j : k ≠ vs[j].center := by
          intro heq; subst heq
          rw [hmiddle_eq j hj] at hlt
          have : vs[q].extreme < vs[j].middle.range.lo := by simpa [LocalFractal.extreme, hq_bot] using hmid_qj.1
          exact lt_asymm hlt this
        have hltL : bars[k].range.lo < bars[vs[q].center].range.lo := by
          rw [hmiddle_eq q (by omega)]
          simpa [LocalFractal.extreme, hq_bot] using hlt
        have hltR : bars[k].range.lo < bars[vs[j].center].range.lo := by
          rw [hmiddle_eq j hj]
          exact lt_trans hlt (by simpa [LocalFractal.extreme, hq_bot] using hmid_qj.1)
        obtain ⟨b, hb_mem, hb_k, hbL, hbR, hb_ext⟩ :=
          exists_bottom_between_of_lo_lt hfree (by omega) (by omega) (hcenter_lt j hj) hltL hltR
        have hb_ge := hbot_ge_q b hb_mem (lt_trans (hmono_center hq1 (by omega)) hbL) hbR hb_k
        exact not_lt_of_ge (le_trans hb_ge hb_ext) hlt
      exact ⟨by rw [hq_bot, hj_top]; simp, hsp.1, hsp.2.1, hsp.2.2.1,
        by simp only [hq_bot, ↓reduceIte]; exact hmid_qj,
        fun hreq => by simp only [hq_bot, ↓reduceIte]; exact hdisj_qj hreq,
        henv_qj⟩
  -- 打包回 interior filter
  have hp_int : vs[p] ∈ vs.filter (fun z => vs[i].first < z.first && z.first < vs[j].first) :=
    List.mem_filter.mpr ⟨List.getElem_mem (by omega), by
      simp [hmono_first hp1 (by omega), hmono_first hp2 hj]⟩
  have hq_int : vs[q] ∈ vs.filter (fun z => vs[i].first < z.first && z.first < vs[j].first) :=
    List.mem_filter.mpr ⟨List.getElem_mem (by omega), by
      simp [hmono_first (by omega) (by omega), hmono_first hq2 hj]⟩
  exact ⟨vs[p], hp_int, hvp_ip, vs[q], hq_int, hvp_pq, hvp_qj⟩

/-- 一般细分引理（同时覆盖底起与顶起，经序对偶秒证顶起分支）。 -/
private theorem exists_subdiv_any {r : PenRule} {bars : List (MergedBar P)}
    (hfree : IsInclusionFree bars)
    (hch : (scanLocalFractals bars).IsChain (ValidPenPair r bars))
    {i j : Nat} (hij : i + 3 ≤ j) (hj : j < (scanLocalFractals bars).length)
    (hvp_ij : ValidPenPair r bars (scanLocalFractals bars)[i] (scanLocalFractals bars)[j]) :
    ∃ x ∈ (scanLocalFractals bars).filter (fun z => (scanLocalFractals bars)[i].first < z.first && z.first < (scanLocalFractals bars)[j].first),
      ValidPenPair r bars (scanLocalFractals bars)[i] x ∧
      ∃ y ∈ (scanLocalFractals bars).filter (fun z => (scanLocalFractals bars)[i].first < z.first && z.first < (scanLocalFractals bars)[j].first),
        ValidPenPair r bars x y ∧ ValidPenPair r bars y (scanLocalFractals bars)[j] := by
  cases hi : (scanLocalFractals bars)[i].kind with
  | bottom => exact exists_subdiv_bottom hfree hch hij hj hi hvp_ij
  | top =>
    have hfreeD : IsInclusionFree (bars.map dualMergedBar) :=
      (isInclusionFree_dualMergedBar_iff bars).mpr hfree
    have hchD : (scanLocalFractals (bars.map dualMergedBar)).IsChain (ValidPenPair r (bars.map dualMergedBar)) := by
      rw [scanLocalFractals_dual]
      exact (isChain_dual_iff_aux r bars (scanLocalFractals bars)).mpr hch
    have hjD : j < (scanLocalFractals (bars.map dualMergedBar)).length := by
      rw [scanLocalFractals_dual, List.length_map]; exact hj
    have hget_i : (scanLocalFractals (bars.map dualMergedBar))[i]'(by omega) =
        dualLocalFractal (scanLocalFractals bars)[i] := by
      simp [scanLocalFractals_dual]
    have hget_j : (scanLocalFractals (bars.map dualMergedBar))[j]'hjD =
        dualLocalFractal (scanLocalFractals bars)[j] := by
      simp [scanLocalFractals_dual]
    have hiD : (scanLocalFractals (bars.map dualMergedBar))[i]'(by omega) |>.kind = .bottom := by
      rw [hget_i]; simp [dualLocalFractal, flipKind, hi]
    have hvpD : ValidPenPair r (bars.map dualMergedBar)
        ((scanLocalFractals (bars.map dualMergedBar))[i]'(by omega))
        ((scanLocalFractals (bars.map dualMergedBar))[j]'hjD) := by
      rw [hget_i, hget_j]
      exact (validPenPair_dual r bars _ _).mpr hvp_ij
    obtain ⟨xD, hxD_int, hixD, yD, hyD_int, hxyD, hyjD⟩ :=
      exists_subdiv_bottom hfreeD hchD hij hjD hiD hvpD
    rw [hget_i, hget_j, scanLocalFractals_dual, List.filter_map] at hxD_int hyD_int hixD hyjD
    obtain ⟨x, hx_int, rfl⟩ := List.mem_map.mp hxD_int
    obtain ⟨y, hy_int, rfl⟩ := List.mem_map.mp hyD_int
    exact ⟨x, hx_int, (validPenPair_dual r bars _ _).mp hixD,
           y, hy_int, (validPenPair_dual r bars _ _).mp hxyD,
           (validPenPair_dual r bars _ _).mp hyjD⟩
where
  isChain_dual_iff_aux (r : PenRule) (bars : List (MergedBar P)) (xs : List (LocalFractal P)) :
      (xs.map dualLocalFractal).IsChain (ValidPenPair r (bars.map dualMergedBar)) ↔
        xs.IsChain (ValidPenPair r bars) := by
    induction xs with
    | nil => simp
    | cons a rest ih =>
      cases rest with
      | nil => simp
      | cons b bs =>
        simp only [List.map_cons, List.isChain_cons_cons, validPenPair_dual]
        exact and_congr_right fun _ => ih

/-! ## 第四部分：唯一性定理（同时覆盖第 5 项 T-U1-2 与第 6 项 R-10） -/

/-- 由 `penChoicesSaturatedOld` 从任意前缀位置拆出：链尾不可延伸、相邻不可细分。 -/
private theorem satOld_tail_no_append {r : PenRule} {bars : List (MergedBar P)}
    {allPivots : List (LocalFractal P)} :
    ∀ (xs : List (LocalFractal P)) (prior : Option (LocalFractal P)),
      penChoicesSaturatedOld r bars allPivots prior xs = true →
      ∀ (a : LocalFractal P), xs.getLast? = some a →
        ∀ v ∈ allPivots, ¬ ValidPenPair r bars a v := by
  intro xs
  induction xs with
  | nil => intro _ _ _ h; simp at h
  | cons x rest ih =>
    intro prior hsat a hlast v hv hvp
    unfold penChoicesSaturatedOld at hsat
    dsimp only at hsat
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hsat
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      have hce2 := hsat.1.1.1.2
      simp only [List.head?_nil, Option.isNone_none, Bool.true_and, List.any_eq_false] at hce2
      exact hce2 v hv (decide_eq_true hvp)
    | cons b bs =>
      have hlast' : (b :: bs).getLast? = some a := by simpa using hlast
      exact ih (some x) hsat.2 a hlast' v hv hvp

private theorem satOld_no_subdiv {r : PenRule} {bars : List (MergedBar P)}
    {allPivots : List (LocalFractal P)} :
    ∀ (xs : List (LocalFractal P)) (prior : Option (LocalFractal P)),
      penChoicesSaturatedOld r bars allPivots prior xs = true →
      ∀ (k : Nat) (hk : k + 1 < xs.length),
        let a := xs[k]
        let b := xs[k + 1]
        let interior := allPivots.filter (fun z => a.first < z.first && z.first < b.first)
        ¬ ∃ x ∈ interior, ValidPenPair r bars a x ∧
            ∃ y ∈ interior, ValidPenPair r bars x y ∧ ValidPenPair r bars y b := by
  intro xs
  induction xs with
  | nil => intro _ _ k hk; simp at hk
  | cons x rest ih =>
    intro prior hsat k hk
    unfold penChoicesSaturatedOld at hsat
    dsimp only at hsat
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsat
    cases k with
    | zero =>
      cases rest with
      | nil => simp at hk
      | cons b bs =>
        have hsub := hsat.1.2
        simp only [List.head?_cons, Option.any_some, List.any_eq_false] at hsub
        rintro ⟨u, hu, hxu, v, hv, huv, hvb⟩
        have h1 := hsub u hu
        simp only [Bool.and_eq_true, not_and] at h1
        have h2 := h1 (decide_eq_true hxu)
        have h3 := List.any_eq_true.mpr ⟨v, hv, by simp [huv, hvb]⟩
        exact h2 h3
    | succ k' =>
      exact ih (some x) hsat.2 k' (by simpa using hk)

/-- 若 `xs.Sublist vs`，且 `vs` 按 `first` 严格递增，则 `xs` 各项对应 `vs` 中严格递增下标。 -/
private theorem sublist_index_step {vs : List (LocalFractal P)}
    (hpw : vs.Pairwise (fun a b => a.first < b.first)) :
    ∀ {xs : List (LocalFractal P)}, xs.Sublist vs →
      ∀ (k : Nat) (hk : k < xs.length),
        ∃ idx, (hidx : idx < vs.length) ∧ vs[idx] = xs[k] := by
  intro xs hsub k hk
  have hmem : xs[k] ∈ vs := hsub.subset (List.getElem_mem hk)
  obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
  exact ⟨idx, hidx, heq⟩

private theorem idx_unique_of_pairwise {vs : List (LocalFractal P)}
    (hpw : vs.Pairwise (fun a b => a.first < b.first))
    {i j : Nat} (hi : i < vs.length) (hj : j < vs.length)
    (heq : vs[i] = vs[j]) : i = j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hlt_f := (List.pairwise_iff_getElem.mp hpw) i j hi hj hlt
    rw [heq] at hlt_f
    exact absurd hlt_f (Nat.lt_irrefl _)
  · rfl
  · have hlt_f := (List.pairwise_iff_getElem.mp hpw) j i hj hi hgt
    rw [heq] at hlt_f
    exact absurd hlt_f (Nat.lt_irrefl _)

private theorem idx_lt_of_first_lt {vs : List (LocalFractal P)}
    (hpw : vs.Pairwise (fun a b => a.first < b.first))
    {i j : Nat} (hi : i < vs.length) (hj : j < vs.length)
    (hlt : vs[i].first < vs[j].first) : i < j := by
  by_contra hge
  push_neg at hge
  rcases eq_or_lt_of_le hge with rfl | hgt
  · exact Nat.lt_irrefl _ hlt
  · have h2 := (List.pairwise_iff_getElem.mp hpw) j i hj hi hgt
    omega

/-- 统一条件唯一性主定理（同时覆盖第 5 项 `T-U1-2` 与第 6 项 `R-10`）：
对任意线性序价格、任意笔规则 `r : PenRule`（无论 `r.requireDisjointFractal` 为假还是为真）、
任意无包含合并 K 线列 `bars`，若 `allPivots := scanLocalFractals bars` 满足相邻两两成笔，
则：
1. 满足旧版合法分解谓词 S 的分解 `xs` 必等于全表 `allPivots`；
2. 全表 `allPivots` 本身满足强化合法分解谓词 `ValidPenDecomp`（S⁺）；
3. 满足 S⁺ 的分解亦恰为全表 `allPivots`，且 `penPivots r bars tie = allPivots`。 -/
theorem tu12_r10_unique_decomp_any_rule (r : PenRule) (bars : List (MergedBar P))
    (hfree : IsInclusionFree bars)
    (hch : (scanLocalFractals bars).IsChain (ValidPenPair r bars)) :
    (∀ xs, ValidPenDecompOld r bars xs ↔ xs = scanLocalFractals bars) ∧
    (∀ xs, ValidPenDecomp r bars xs ↔ xs = scanLocalFractals bars) ∧
    ValidPenDecomp r bars (scanLocalFractals bars) ∧
    (∀ tie, penPivots r bars tie = scanLocalFractals bars) := by
  let vs := scanLocalFractals bars
  have hpw := scanLocalFractals_pairwise_first bars
  have honly : ∀ xs, ValidPenDecompOld r bars xs → xs = vs := by
    intro xs ⟨hsub, hxch, hne, hsat⟩
    cases hvs : vs with
    | nil =>
      rw [hvs] at hsub
      exact List.sublist_nil.mp hsub
    | cons v0 vrest =>
      have hxs_ne : xs ≠ [] := by
        intro hnil
        have h1 := hne (by simp [hnil])
        simp [vs, hvs] at h1
      have hxs_pos : 0 < xs.length := List.length_pos_iff.mpr hxs_ne
      have hvs_pos : 0 < vs.length := by simp [hvs]
      -- 首项必为 vs[0]
      have hhead_eq : xs[0] = vs[0] := by
        obtain ⟨idx, hidx, hget⟩ := sublist_index_step hpw hsub 0 hxs_pos
        cases idx with
        | zero => exact hget.symm
        | succ idx' =>
          exfalso
          have hprev_vp : ValidPenPair r bars vs[idx'] vs[idx' + 1] :=
            isChain_getElem hch (k := idx') hidx
          rw [hget] at hprev_vp
          cases hxs_cons : xs with
          | nil => exact hxs_ne hxs_cons
          | cons a rest =>
            rw [hxs_cons] at hsat
            have ha_eq : xs[0] = a := by simp [hxs_cons]
            rw [ha_eq] at hprev_vp
            unfold penChoicesSaturatedOld at hsat
            dsimp only at hsat
            simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
              Option.isNone_none, Bool.true_and, List.any_eq_false] at hsat
            exact hsat.1.1.1.1 vs[idx'] (List.getElem_mem (by omega)) (decide_eq_true hprev_vp)
      -- 归纳证对所有 k < xs.length，k < vs.length 且 xs[k] = vs[k]
      have hprefix : ∀ (k : Nat) (hk : k < xs.length), ∃ hkv : k < vs.length, xs[k] = vs[k] := by
        intro k
        induction k with
        | zero => intro _; exact ⟨hvs_pos, hhead_eq⟩
        | succ k ih =>
          intro hk
          obtain ⟨hkv, hprev_eq⟩ := ih (by omega)
          obtain ⟨j, hj, hget_j⟩ := sublist_index_step hpw hsub (k + 1) hk
          have hvp_kj : ValidPenPair r bars vs[k] vs[j] := by
            have h := isChain_getElem hxch (k := k) hk
            rw [hprev_eq, ← hget_j] at h
            exact h
          have hk_lt_j : k < j := idx_lt_of_first_lt hpw hkv hj (by have := hvp_kj.2.1; omega)
          have hmod_ne : k % 2 ≠ j % 2 := by
            have h := (chain_trans_spacings hch hk_lt_j hj).2.2.2
            intro hm; exact hvp_kj.1 (h.mpr hm)
          by_cases hstep : j = k + 1
          · subst hstep
            exact ⟨hj, hget_j.symm⟩
          · exfalso
            have hij3 : k + 3 ≤ j := by omega
            obtain ⟨x, hx_int, hkx, y, hy_int, hxy, hyj⟩ :=
              exists_subdiv_any hfree hch hij3 hj hvp_kj
            have hno := satOld_no_subdiv xs none hsat k hk
            rw [hprev_eq, ← hget_j] at hno
            exact hno ⟨x, hx_int, hkx, y, hy_int, hxy, hyj⟩
      -- 长度必等于 vs.length（否则尾端可向后延伸）
      have hlen_eq : xs.length = vs.length := by
        obtain ⟨hlv, hlast_eq⟩ := hprefix (xs.length - 1) (by omega)
        by_contra hne_len
        have hlt_len : xs.length < vs.length := by
          have := hsub.length_le; omega
        have hnext_vp : ValidPenPair r bars vs[xs.length - 1] vs[xs.length] := by
          have h := isChain_getElem hch (k := xs.length - 1) (by omega)
          have h1 : xs.length - 1 + 1 = xs.length := by omega
          simpa [h1] using h
        have hlast_opt : xs.getLast? = some xs[xs.length - 1] := by
          rw [List.getLast?_eq_getElem?]
          exact List.getElem?_eq_getElem (by omega)
        rw [hlast_eq] at hlast_opt
        exact satOld_tail_no_append xs none hsat vs[xs.length - 1] hlast_opt
          vs[xs.length] (List.getElem_mem hlt_len) hnext_vp
      exact List.ext_getElem hlen_eq (fun k hk _ => (hprefix k hk).2)
  have hparse_eq : ∀ tie, penPivots r bars tie = vs := fun tie =>
    honly (penPivots r bars tie) (inv1_validPenDecompOld r bars tie)
  have hvs_sat_plus : ValidPenDecomp r bars vs := by
    rw [← hparse_eq .preferEarlier]
    exact inv1_validPenDecomp r bars .preferEarlier
  have hvs_sat_old : ValidPenDecompOld r bars vs :=
    validPenDecompOld_of_validPenDecomp r bars vs hvs_sat_plus
  refine ⟨?_, ?_, hvs_sat_plus, hparse_eq⟩
  · intro xs
    exact ⟨honly xs, fun h => h ▸ hvs_sat_old⟩
  · intro xs
    exact ⟨fun h => honly xs (validPenDecompOld_of_validPenDecomp r bars xs h),
           fun h => h ▸ hvs_sat_plus⟩

/-- 第 5 项专用定理（T-U1-2）：`r.requireDisjointFractal = false` 时的条件唯一性。 -/
theorem item5_tu12_unique_decomp (r : PenRule) (bars : List (MergedBar P))
    (_hdisj : r.requireDisjointFractal = false)
    (hfree : IsInclusionFree bars)
    (hch : (scanLocalFractals bars).IsChain (ValidPenPair r bars)) :
    (∀ xs, ValidPenDecompOld r bars xs ↔ xs = scanLocalFractals bars) ∧
    ValidPenDecomp r bars (scanLocalFractals bars) := by
  have h := tu12_r10_unique_decomp_any_rule r bars hfree hch
  exact ⟨h.1, h.2.2.1⟩

/-- 第 6 项专用定理（R-10）：`r.requireDisjointFractal = true` 时的条件唯一性（与 T-U1-2 同样成立，区分旧 S 与 S⁺）。 -/
theorem item6_r10_unique_decomp_disjoint (r : PenRule) (bars : List (MergedBar P))
    (_hdisj : r.requireDisjointFractal = true)
    (hfree : IsInclusionFree bars)
    (hch : (scanLocalFractals bars).IsChain (ValidPenPair r bars)) :
    (∀ xs, ValidPenDecompOld r bars xs ↔ xs = scanLocalFractals bars) ∧
    (∀ xs, ValidPenDecomp r bars xs ↔ xs = scanLocalFractals bars) ∧
    ValidPenDecomp r bars (scanLocalFractals bars) := by
  have h := tu12_r10_unique_decomp_any_rule r bars hfree hch
  exact ⟨h.1, h.2.1, h.2.2.1⟩

#print axioms tu12_r10_unique_decomp_any_rule
#print axioms item5_tu12_unique_decomp
#print axioms item6_r10_unique_decomp_disjoint

end Fm2560
