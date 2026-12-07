module

public import Chan.Proofs.PenInvariantsBase
public import Chan.Proofs.PenInvariantsOldDecomp
public import Chan.Proofs.PenInvariantsDecomp
public import Chan.Proofs.PenInvariantsDual

/-!
# 无包含全合法分型链的条件唯一性（#2560 第 5 项 T-U1-2 与第 6 项 R-10）

本模块形式化证明 #2560 第 5 项（T-U1-2）与第 6 项（R-10），并将两者统一为对任意
`Chan.Defs.Base.PenRule` 成立的强定理 `tu12_r10_unique_decomp_any_rule`：
保留无包含前提 `Chan.Defs.Base.IsInclusionFree`，在 `Chan.Defs.Base.scanLocalFractals` 相邻
两两满足 `Chan.Defs.Base.ValidPenPair` 时，显式区分旧版分解谓词
`Chan.Proofs.PenInvariantsOldDecomp.ValidPenDecompOld`（旧 S）与主干强化谓词
`Chan.Defs.Base.ValidPenDecomp`（S⁺），证出二者唯一解均为全表，且任意破平策略下的
`Chan.Defs.Base.penPivots` 输出均为全表。

开关为真的非空正例与被该开关拦截的负例见证见
`ChanTest.PenInvariantsWitnesses.witness_r10_disjoint_switch_separation`。
-/

@[expose] public section

namespace Chan.Proofs.PenInvariantsUniqueness

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path
open Chan.Proofs.PenInvariantsBase
open Chan.Proofs.PenInvariantsOldDecomp
open Chan.Proofs.PenInvariantsDecomp
open Chan.Proofs.PenInvariantsDual


universe u
variable {P : Type u} [LinearOrder P]

/-! ## 第一部分：无包含序列的几何性质与内部极值分型存在性 -/

private theorem strictUp_or_strictDown_of_not_hasInclusion {a b : Bar P}
    (h : ¬ hasInclusion a b) : a.strictUp b ∨ b.strictUp a := by
  unfold hasInclusion Bar.contains Bar.strictUp at *
  push Not at h
  obtain ⟨h1, h2⟩ := h
  rcases lt_trichotomy a.lo b.lo with hlt | heq | hgt
  · left; exact ⟨hlt, h1 (le_of_lt hlt)⟩
  · exfalso
    rcases le_total a.hi b.hi with hle | hle
    · exact not_lt_of_ge hle (h2 (le_of_eq heq.symm))
    · exact not_lt_of_ge hle (h1 (le_of_eq heq))
  · right; exact ⟨hgt, h2 (le_of_lt hgt)⟩

private theorem hi_ne_of_not_hasInclusion {a b : Bar P} (h : ¬ hasInclusion a b) : a.hi ≠ b.hi := by
  rcases strictUp_or_strictDown_of_not_hasInclusion h with h1 | h2
  · exact ne_of_lt h1.2
  · exact ne_of_gt h2.2

private theorem strictUp_of_not_hasInclusion_hi_lt {a b : Bar P}
    (h : ¬ hasInclusion a b) (hlt : a.hi < b.hi) : a.strictUp b := by
  rcases strictUp_or_strictDown_of_not_hasInclusion h with h1 | h2
  · exact h1
  · exact absurd hlt (not_lt_of_gt h2.2)

private theorem strictDown_of_not_hasInclusion_hi_gt {a b : Bar P}
    (h : ¬ hasInclusion a b) (hgt : b.hi < a.hi) : a.strictDown b := by
  rcases strictUp_or_strictDown_of_not_hasInclusion h with h1 | h2
  · exact absurd hgt (not_lt_of_gt h1.2)
  · exact h2

private theorem isInclusionFree_adj {bars : List (MergedBar P)} (hfree : IsInclusionFree bars)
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
  | [] => simp at hk
  | [_] => simp at hk
  | [_, _] => simp at hk; omega
termination_by bs.length

/-- 当 `0 < d` 时，函数 `f` 在非空自然数区间 `(L, L + d]` 上至少有一个最大值下标 `m`。 -/
private theorem exists_argmax_range {α : Type _} [LinearOrder α] (f : Nat → α) :
    ∀ (d L : Nat), 0 < d →
      ∃ m, L < m ∧ m ≤ L + d ∧ ∀ j, L < j → j ≤ L + d → f j ≤ f m
  | 0, _, h => by omega
  | 1, L, _ => ⟨L + 1, by omega, by omega, fun j hj1 hj2 => by
      have hjeq : j = L + 1 := by omega
      rw [hjeq]⟩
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
private theorem exists_top_between_of_hi_gt {bars : List (MergedBar P)} (hfree : IsInclusionFree bars)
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
  have hadj_prev : ¬ hasInclusion bars[m - 1].range bars[m].range := by
    have h := isInclusionFree_adj hfree (k := m - 1) (by omega)
    simpa [show m - 1 + 1 = m by omega] using h
  have hadj_next : ¬ hasInclusion bars[m].range bars[m + 1].range :=
    isInclusionFree_adj hfree (k := m) (by omega)
  have hprev_lt : bars[m - 1].range.hi < bars[m].range.hi := by
    by_cases hEq : m - 1 = L
    · simp only [hEq]; exact hL_lt_m
    · have hle : bars[m - 1].range.hi ≤ bars[m].range.hi := by
        have h := hmax (m - 1) (by omega) (by omega)
        simpa [f, show m - 1 < bars.length by omega, hm_lt] using h
      exact lt_of_le_of_ne hle (hi_ne_of_not_hasInclusion hadj_prev)
  have hnext_lt : bars[m + 1].range.hi < bars[m].range.hi := by
    by_cases hEq : m + 1 = R
    · simp only [hEq]; exact hR_lt_m
    · have hle : bars[m + 1].range.hi ≤ bars[m].range.hi := by
        have h := hmax (m + 1) (by omega) (by omega)
        simpa [f, show m + 1 < bars.length by omega, hm_lt] using h
      exact lt_of_le_of_ne hle (hi_ne_of_not_hasInclusion hadj_next).symm
  have hup : bars[m - 1].range.strictUp bars[m].range :=
    strictUp_of_not_hasInclusion_hi_lt hadj_prev hprev_lt
  have hdown : bars[m].range.strictDown bars[m + 1].range :=
    strictDown_of_not_hasInclusion_hi_gt hadj_next hnext_lt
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
private theorem exists_bottom_between_of_lo_lt {bars : List (MergedBar P)} (hfree : IsInclusionFree bars)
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

private theorem top_range_hi_eq_extreme {f : LocalFractal P} (hk : f.kind = .top) :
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

private theorem bottom_range_lo_eq_extreme {f : LocalFractal P} (hk : f.kind = .bottom) :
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

private theorem isChain_getElem {α : Type _} {R : α → α → Prop} {l : List α} (h : l.IsChain R)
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

/-! ## 第三部分：核心细分引理（拆分三边，同时覆盖 `PenRule.requireDisjointFractal` 取 `false` 与 `true`） -/

private theorem exists_max_idx_aux (vs : List (LocalFractal P)) (lo : Nat) (k : FractalKind) :
    ∀ (d : Nat) (hbound : lo + d < vs.length),
      (∃ t, ∃ ht : t < lo + d, lo < t ∧ (vs[t]'(by omega)).kind = k) →
      ∃ p, ∃ hp2 : p < lo + d, lo < p ∧ (vs[p]'(by omega)).kind = k ∧
        ∀ t (_ : lo < t) (ht2 : t < lo + d), (vs[t]'(by omega)).kind = k →
          (vs[t]'(by omega)).extreme ≤ (vs[p]'(by omega)).extreme
  | 0, _, ⟨_, ht2, ht1, _⟩ => by omega
  | d + 1, hbound, hex => by
    have hd_lt : lo + d < vs.length := by omega
    by_cases hlast : lo < lo + d ∧ (vs[lo + d]'hd_lt).kind = k
    · by_cases hprev : ∃ t, ∃ ht : t < lo + d, lo < t ∧ (vs[t]'(by omega)).kind = k
      · obtain ⟨p, hp2, hp1, hpk, hpmax⟩ := exists_max_idx_aux vs lo k d hd_lt hprev
        rcases le_total (vs[lo + d]'hd_lt).extreme (vs[p]'(by omega)).extreme with hle | hle
        · refine ⟨p, by omega, hp1, hpk, fun t ht1 ht2 htk => ?_⟩
          by_cases hteq : t = lo + d
          · subst hteq; exact hle
          · exact hpmax t ht1 (by omega) htk
        · refine ⟨lo + d, by omega, hlast.1, hlast.2, fun t ht1 ht2 htk => ?_⟩
          by_cases hteq : t = lo + d
          · subst hteq; exact le_refl _
          · exact le_trans (hpmax t ht1 (by omega) htk) hle
      · refine ⟨lo + d, by omega, hlast.1, hlast.2, fun t ht1 ht2 htk => ?_⟩
        by_cases hteq : t = lo + d
        · subst hteq; exact le_refl _
        · exact absurd ⟨t, by omega, ht1, htk⟩ hprev
    · have hprev : ∃ t, ∃ ht : t < lo + d, lo < t ∧ (vs[t]'(by omega)).kind = k := by
        obtain ⟨t, ht2, ht1, htk⟩ := hex
        by_cases hteq : t = lo + d
        · subst hteq; exact absurd ⟨ht1, htk⟩ hlast
        · exact ⟨t, by omega, ht1, htk⟩
      obtain ⟨p, hp2, hp1, hpk, hpmax⟩ := exists_max_idx_aux vs lo k d hd_lt hprev
      refine ⟨p, by omega, hp1, hpk, fun t ht1 ht2 htk => ?_⟩
      by_cases hteq : t = lo + d
      · subst hteq; exact absurd ⟨ht1, htk⟩ hlast
      · exact hpmax t ht1 (by omega) htk

private theorem exists_max_idx_in_range {vs : List (LocalFractal P)}
    {lo hi : Nat} (hhi : hi < vs.length) (k : FractalKind)
    (hex : ∃ t, ∃ ht : t < hi, lo < t ∧ (vs[t]'(by omega)).kind = k) :
    ∃ p, ∃ hp2 : p < hi, lo < p ∧ (vs[p]'(by omega)).kind = k ∧
      ∀ t (_ : lo < t) (ht2 : t < hi), (vs[t]'(by omega)).kind = k →
        (vs[t]'(by omega)).extreme ≤ (vs[p]'(by omega)).extreme := by
  have hlo_lt : lo < hi := by obtain ⟨t, ht2, ht1, _⟩ := hex; omega
  have hbound : lo + (hi - lo) < vs.length := by omega
  have hex' : ∃ t, ∃ ht : t < lo + (hi - lo), lo < t ∧ (vs[t]'(by omega)).kind = k := by
    obtain ⟨t, ht2, ht1, htk⟩ := hex
    exact ⟨t, by omega, ht1, htk⟩
  obtain ⟨p, hp2, hp1, hpk, hpmax⟩ := exists_max_idx_aux vs lo k (hi - lo) hbound hex'
  exact ⟨p, by omega, hp1, hpk, fun t ht1 ht2 htk => hpmax t ht1 (by omega) htk⟩

private theorem exists_min_idx_in_range {vs : List (LocalFractal P)}
    {lo hi : Nat} (hhi : hi < vs.length) (k : FractalKind)
    (hex : ∃ t, ∃ ht : t < hi, lo < t ∧ (vs[t]'(by omega)).kind = k) :
    ∃ q, ∃ hq2 : q < hi, lo < q ∧ (vs[q]'(by omega)).kind = k ∧
      ∀ t (_ : lo < t) (ht2 : t < hi), (vs[t]'(by omega)).kind = k →
        (vs[q]'(by omega)).extreme ≤ (vs[t]'(by omega)).extreme := by
  let vsD := vs.map dualLocalFractal
  have hhiD : hi < vsD.length := by simpa [vsD] using hhi
  have hexD : ∃ t, ∃ ht : t < hi, lo < t ∧ (vsD[t]'(by omega)).kind = flipKind k := by
    obtain ⟨t, ht2, ht1, htk⟩ := hex
    exact ⟨t, ht2, ht1, by simp [vsD, dualLocalFractal, htk]⟩
  obtain ⟨q, hq2, hq1, hqk, hqmax⟩ := exists_max_idx_in_range hhiD (flipKind k) hexD
  have hqk' : (vs[q]'(by omega)).kind = k := by
    simp only [vsD, List.getElem_map, dualLocalFractal] at hqk
    cases h1 : (vs[q]'(by omega)).kind <;> cases k <;> simp [flipKind, h1] at hqk ⊢
  refine ⟨q, hq2, hq1, hqk', fun t ht1 ht2 htk => ?_⟩
  have htkD : (vsD[t]'(by omega)).kind = flipKind k := by simp [vsD, dualLocalFractal, htk]
  have hleD := hqmax t ht1 ht2 htkD
  simpa [vsD, dualLocalFractal_extreme] using hleD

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

private theorem env_all_of_forall {bars : List (MergedBar P)} {a b : LocalFractal P}
    (hle : a.center ≤ b.center)
    (h : ∀ k, a.center ≤ k → k ≤ b.center → (hk : k < bars.length) →
      min a.extreme b.extreme ≤ bars[k].range.lo ∧ bars[k].range.hi ≤ max a.extreme b.extreme) :
    ((bars.drop a.center).take (b.center - a.center + 1)).all
      (fun k => min a.extreme b.extreme ≤ k.range.lo && k.range.hi ≤ max a.extreme b.extreme) = true := by
  rw [List.all_eq_true]
  intro bar hbar
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hbar
  rw [List.length_take, List.length_drop] at hidx
  have ⟨hidx_lt_span, hidx_lt_drop⟩ := Nat.lt_min.mp hidx
  have hpos_lt : a.center + idx < bars.length := by omega
  have hbar_eq : bars[a.center + idx] = bar := by
    rw [List.getElem_take, List.getElem_drop] at hget
    exact hget
  rw [← hbar_eq]
  have hb := h (a.center + idx) (by omega) (by omega) hpos_lt
  simp [hb.1, hb.2]

private theorem scan_center_lt {bars : List (MergedBar P)} {t : Nat}
    (ht : t < (scanLocalFractals bars).length) :
    (scanLocalFractals bars)[t].center < bars.length := by
  have hget := (scanLocalFractals_bars_getElem? bars (List.getElem_mem ht)).2.1
  exact (List.getElem?_eq_some_iff.mp hget).1

private theorem scan_middle_eq {bars : List (MergedBar P)} {t : Nat}
    (ht : t < (scanLocalFractals bars).length) :
    bars[(scanLocalFractals bars)[t].center]'(scan_center_lt ht) = (scanLocalFractals bars)[t].middle := by
  have hget := (scanLocalFractals_bars_getElem? bars (List.getElem_mem ht)).2.1
  exact (List.getElem?_eq_some_iff.mp hget).2

private theorem scan_mono_center {r : PenRule} {bars : List (MergedBar P)}
    (hch : (scanLocalFractals bars).IsChain (ValidPenPair r bars))
    {u v : Nat} (huv : u < v) (hv : v < (scanLocalFractals bars).length) :
    (scanLocalFractals bars)[u].center < (scanLocalFractals bars)[v].center := by
  have h := (chain_trans_spacings hch huv hv).1
  simp only [LocalFractal.center]; omega

/-- 细分边 1：`ValidPenPair r bars vs[i] vs[p]`。 -/
private theorem subdiv_edge_ip {r : PenRule} {bars : List (MergedBar P)}
    (hfree : IsInclusionFree bars)
    (hch : (scanLocalFractals bars).IsChain (ValidPenPair r bars))
    {i p j : Nat} (hp1 : i < p) (hp2 : p < j) (hj : j < (scanLocalFractals bars).length)
    (hi_bot : (scanLocalFractals bars)[i].kind = .bottom)
    (hp_top : (scanLocalFractals bars)[p].kind = .top)
    (hvp_ij : ValidPenPair r bars (scanLocalFractals bars)[i] (scanLocalFractals bars)[j])
    (hp_max : ∀ t (_ : i < t) (_ : t < j), ((scanLocalFractals bars)[t]'(by omega)).kind = .top →
      ((scanLocalFractals bars)[t]'(by omega)).extreme ≤ (scanLocalFractals bars)[p].extreme) :
    ValidPenPair r bars (scanLocalFractals bars)[i] (scanLocalFractals bars)[p] := by
  have hstep_i : ValidPenPair r bars (scanLocalFractals bars)[i] (scanLocalFractals bars)[i + 1] :=
    isChain_getElem hch (k := i) (by omega)
  by_cases hpi : p = i + 1
  · subst hpi; exact hstep_i
  · have hi1_top : (scanLocalFractals bars)[i + 1].kind = .top := by
      cases h : (scanLocalFractals bars)[i + 1].kind
      · rfl
      · exact absurd (hi_bot.trans h.symm) hstep_i.1
    have hstep_p_prev : ValidPenPair r bars (scanLocalFractals bars)[p - 1] (scanLocalFractals bars)[p] := by
      have h := isChain_getElem hch (k := p - 1) (by omega)
      simpa [show p - 1 + 1 = p by omega] using h
    have hp_prev_bot : (scanLocalFractals bars)[p - 1].kind = .bottom := by
      cases h : (scanLocalFractals bars)[p - 1].kind
      · exact absurd (h.trans hp_top.symm) hstep_p_prev.1
      · rfl
    have hsp := chain_trans_spacings hch hp1 (by omega)
    have hij_ext := extreme_lt_of_validPenPair_bottom hvp_ij hi_bot
    have hmin_ij : min (scanLocalFractals bars)[i].extreme (scanLocalFractals bars)[j].extreme =
        (scanLocalFractals bars)[i].extreme := min_eq_left (le_of_lt hij_ext)
    have hp_prev_env := validPenPair_env_at hvp_ij
      (c := (scanLocalFractals bars)[p - 1].center)
      (le_of_lt (scan_mono_center hch (u := i) (v := p - 1) (by omega) (by omega)))
      (le_of_lt (scan_mono_center hch (u := p - 1) (v := j) (by omega) hj))
      (scan_center_lt (t := p - 1) (by omega))
    rw [hmin_ij, scan_middle_eq (t := p - 1) (by omega)] at hp_prev_env
    have hi1_le_p := hp_max (i + 1) (by omega) (by omega) hi1_top
    have hmid_ip : (scanLocalFractals bars)[i].middle.range.strictUp (scanLocalFractals bars)[p].middle.range := by
      have hm1 := hstep_p_prev.2.2.2.2.1
      simp only [hp_prev_bot, ↓reduceIte, Bar.strictUp] at hm1
      have hm2 := hstep_i.2.2.2.2.1
      simp only [hi_bot, ↓reduceIte, Bar.strictUp] at hm2
      simp only [LocalFractal.extreme, hi_bot, hi1_top, hp_top] at hp_prev_env hi1_le_p
      exact ⟨lt_of_le_of_lt hp_prev_env.1 hm1.1, lt_of_lt_of_le hm2.2 hi1_le_p⟩
    have hdisj_ip : r.requireDisjointFractal = true →
        (scanLocalFractals bars)[i].range.strictUp (scanLocalFractals bars)[p].range := by
      intro hreq
      have hd1 := hstep_p_prev.2.2.2.2.2.1 hreq
      simp only [hp_prev_bot, ↓reduceIte, Bar.strictUp] at hd1
      have hd2 := hstep_i.2.2.2.2.2.1 hreq
      simp only [hi_bot, ↓reduceIte, Bar.strictUp] at hd2
      have hlo_le : (scanLocalFractals bars)[i].extreme ≤ (scanLocalFractals bars)[p - 1].extreme := by
        simpa [LocalFractal.extreme, hp_prev_bot] using hp_prev_env.1
      exact ⟨by rw [bottom_range_lo_eq_extreme hi_bot]
                exact lt_of_le_of_lt hlo_le (by rw [← bottom_range_lo_eq_extreme hp_prev_bot]; exact hd1.1),
             by rw [top_range_hi_eq_extreme hp_top]
                exact lt_of_lt_of_le (by rw [← top_range_hi_eq_extreme hi1_top]; exact hd2.2) hi1_le_p⟩
    have hip_ext : (scanLocalFractals bars)[i].extreme < (scanLocalFractals bars)[p].extreme := by
      simp only [LocalFractal.extreme, hi_bot, hp_top]
      exact lt_of_lt_of_le hmid_ip.1 (scanLocalFractals bars)[p].middle.range.ordered
    have henv_ip : ((bars.drop (scanLocalFractals bars)[i].center).take
        ((scanLocalFractals bars)[p].center - (scanLocalFractals bars)[i].center + 1)).all
        (fun k => min (scanLocalFractals bars)[i].extreme (scanLocalFractals bars)[p].extreme ≤ k.range.lo &&
          k.range.hi ≤ max (scanLocalFractals bars)[i].extreme (scanLocalFractals bars)[p].extreme) = true := by
      apply env_all_of_forall (le_of_lt (scan_mono_center hch hp1 (by omega)))
      intro k hk1 hk2 hk_len
      have hk_ij := validPenPair_env_at hvp_ij hk1
        (le_trans hk2 (le_of_lt (scan_mono_center hch hp2 hj))) hk_len
      rw [hmin_ij] at hk_ij
      rw [min_eq_left (le_of_lt hip_ext), max_eq_right (le_of_lt hip_ext)]
      refine ⟨hk_ij.1, ?_⟩
      by_contra hgt
      have hlt : (scanLocalFractals bars)[p].extreme < bars[k].range.hi := not_le.mp hgt
      have hk_ne_i : k ≠ (scanLocalFractals bars)[i].center := by
        intro heq
        have hlt' : (scanLocalFractals bars)[p].extreme <
            (bars[(scanLocalFractals bars)[i].center]'(scan_center_lt (by omega))).range.hi := by
          simpa [heq] using hlt
        rw [scan_middle_eq (t := i) (by omega)] at hlt'
        exact lt_asymm hlt' (by simpa [LocalFractal.extreme, hp_top] using hmid_ip.2)
      have hk_ne_p : k ≠ (scanLocalFractals bars)[p].center := by
        intro heq
        have hlt' : (scanLocalFractals bars)[p].extreme <
            (bars[(scanLocalFractals bars)[p].center]'(scan_center_lt (by omega))).range.hi := by
          simpa [heq] using hlt
        rw [scan_middle_eq (t := p) (by omega)] at hlt'
        simp [LocalFractal.extreme, hp_top] at hlt'
      have hgtL : (bars[(scanLocalFractals bars)[i].center]'(scan_center_lt (by omega))).range.hi < bars[k].range.hi := by
        rw [scan_middle_eq (t := i) (by omega)]
        exact lt_trans (by simpa [LocalFractal.extreme, hp_top] using hmid_ip.2) hlt
      have hgtR : (bars[(scanLocalFractals bars)[p].center]'(scan_center_lt (by omega))).range.hi < bars[k].range.hi := by
        rw [scan_middle_eq (t := p) (by omega)]
        simpa [LocalFractal.extreme, hp_top] using hlt
      obtain ⟨t, ht_mem, ht_k, htL, htR, ht_ext⟩ :=
        exists_top_between_of_hi_gt hfree (by omega) (by omega) (scan_center_lt (by omega)) hgtL hgtR
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ht_mem
      have hidx1 : i < idx := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt'
        · omega
        · have := scan_mono_center hch hlt' (by omega); omega
      have hidx2 : idx < j := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt'
        · have := scan_mono_center hch hp2 hj; omega
        · have := scan_mono_center hch hp2 hj; have := scan_mono_center hch hlt' hidx; omega
      exact not_lt_of_ge (le_trans ht_ext (hp_max idx hidx1 hidx2 ht_k)) hlt
    exact ⟨by rw [hi_bot, hp_top]; simp, hsp.1, hsp.2.1, hsp.2.2.1,
      by simp only [hi_bot, ↓reduceIte]; exact hmid_ip,
      fun hreq => by simp only [hi_bot, ↓reduceIte]; exact hdisj_ip hreq,
      henv_ip⟩

/-- 细分边 2：`ValidPenPair r bars vs[p] vs[q]`。 -/
private theorem subdiv_edge_pq {r : PenRule} {bars : List (MergedBar P)}
    (hfree : IsInclusionFree bars)
    (hch : (scanLocalFractals bars).IsChain (ValidPenPair r bars))
    {i p q j : Nat} (hp1 : i < p) (hq1 : p < q) (hq2 : q < j) (hj : j < (scanLocalFractals bars).length)
    (hp_top : (scanLocalFractals bars)[p].kind = .top)
    (hq_bot : (scanLocalFractals bars)[q].kind = .bottom)
    (hp_max : ∀ t (_ : i < t) (_ : t < j), ((scanLocalFractals bars)[t]'(by omega)).kind = .top →
      ((scanLocalFractals bars)[t]'(by omega)).extreme ≤ (scanLocalFractals bars)[p].extreme)
    (hq_min : ∀ t (_ : p < t) (_ : t < j), ((scanLocalFractals bars)[t]'(by omega)).kind = .bottom →
      (scanLocalFractals bars)[q].extreme ≤ ((scanLocalFractals bars)[t]'(by omega)).extreme) :
    ValidPenPair r bars (scanLocalFractals bars)[p] (scanLocalFractals bars)[q] := by
  have hstep_p_next : ValidPenPair r bars (scanLocalFractals bars)[p] (scanLocalFractals bars)[p + 1] :=
    isChain_getElem hch (k := p) (by omega)
  by_cases hqp : q = p + 1
  · subst hqp; exact hstep_p_next
  · have hp_next_bot : (scanLocalFractals bars)[p + 1].kind = .bottom := by
      cases h : (scanLocalFractals bars)[p + 1].kind
      · exact absurd (hp_top.trans h.symm) hstep_p_next.1
      · rfl
    have hstep_q_prev : ValidPenPair r bars (scanLocalFractals bars)[q - 1] (scanLocalFractals bars)[q] := by
      have h := isChain_getElem hch (k := q - 1) (by omega)
      simpa [show q - 1 + 1 = q by omega] using h
    have hq_prev_top : (scanLocalFractals bars)[q - 1].kind = .top := by
      cases h : (scanLocalFractals bars)[q - 1].kind
      · rfl
      · exact absurd (h.trans hq_bot.symm) hstep_q_prev.1
    have hsp := chain_trans_spacings hch hq1 (by omega)
    have hq_le_p1 := hq_min (p + 1) (by omega) (by omega) hp_next_bot
    have hq1_le_p := hp_max (q - 1) (by omega) (by omega) hq_prev_top
    have hmid_pq : (scanLocalFractals bars)[q].middle.range.strictUp (scanLocalFractals bars)[p].middle.range := by
      have hm1 := hstep_p_next.2.2.2.2.1
      simp only [hp_top, reduceCtorEq, ↓reduceIte, Bar.strictUp] at hm1
      have hm2 := hstep_q_prev.2.2.2.2.1
      simp only [hq_prev_top, reduceCtorEq, ↓reduceIte, Bar.strictUp] at hm2
      simp only [LocalFractal.extreme, hp_top, hq_bot, hp_next_bot, hq_prev_top] at hq_le_p1 hq1_le_p
      exact ⟨lt_of_le_of_lt hq_le_p1 hm1.1, lt_of_lt_of_le hm2.2 hq1_le_p⟩
    have hdisj_pq : r.requireDisjointFractal = true →
        (scanLocalFractals bars)[q].range.strictUp (scanLocalFractals bars)[p].range := by
      intro hreq
      have hd1 := hstep_p_next.2.2.2.2.2.1 hreq
      simp only [hp_top, reduceCtorEq, ↓reduceIte, Bar.strictUp] at hd1
      have hd2 := hstep_q_prev.2.2.2.2.2.1 hreq
      simp only [hq_prev_top, reduceCtorEq, ↓reduceIte, Bar.strictUp] at hd2
      exact ⟨by rw [bottom_range_lo_eq_extreme hq_bot]
                exact lt_of_le_of_lt hq_le_p1 (by rw [← bottom_range_lo_eq_extreme hp_next_bot]; exact hd1.1),
             by rw [top_range_hi_eq_extreme hp_top]
                exact lt_of_lt_of_le (by rw [← top_range_hi_eq_extreme hq_prev_top]; exact hd2.2) hq1_le_p⟩
    have hpq_ext : (scanLocalFractals bars)[q].extreme < (scanLocalFractals bars)[p].extreme := by
      simp only [LocalFractal.extreme, hp_top, hq_bot]
      exact lt_of_lt_of_le hmid_pq.1 (scanLocalFractals bars)[p].middle.range.ordered
    have henv_pq : ((bars.drop (scanLocalFractals bars)[p].center).take
        ((scanLocalFractals bars)[q].center - (scanLocalFractals bars)[p].center + 1)).all
        (fun k => min (scanLocalFractals bars)[p].extreme (scanLocalFractals bars)[q].extreme ≤ k.range.lo &&
          k.range.hi ≤ max (scanLocalFractals bars)[p].extreme (scanLocalFractals bars)[q].extreme) = true := by
      apply env_all_of_forall (le_of_lt (scan_mono_center hch hq1 (by omega)))
      intro k hk1 hk2 hk_len
      rw [min_eq_right (le_of_lt hpq_ext), max_eq_left (le_of_lt hpq_ext)]
      constructor
      · by_contra hlt_q
        have hlt : bars[k].range.lo < (scanLocalFractals bars)[q].extreme := not_le.mp hlt_q
        have hk_ne_p : k ≠ (scanLocalFractals bars)[p].center := by
          intro heq
          have hlt' : (bars[(scanLocalFractals bars)[p].center]'(scan_center_lt (by omega))).range.lo <
              (scanLocalFractals bars)[q].extreme := by simpa [heq] using hlt
          rw [scan_middle_eq (t := p) (by omega)] at hlt'
          exact lt_asymm hlt' (by simpa [LocalFractal.extreme, hq_bot] using hmid_pq.1)
        have hk_ne_q : k ≠ (scanLocalFractals bars)[q].center := by
          intro heq
          have hlt' : (bars[(scanLocalFractals bars)[q].center]'(scan_center_lt (by omega))).range.lo <
              (scanLocalFractals bars)[q].extreme := by simpa [heq] using hlt
          rw [scan_middle_eq (t := q) (by omega)] at hlt'
          simp [LocalFractal.extreme, hq_bot] at hlt'
        have hltL : bars[k].range.lo < (bars[(scanLocalFractals bars)[p].center]'(scan_center_lt (by omega))).range.lo := by
          rw [scan_middle_eq (t := p) (by omega)]
          exact lt_trans hlt (by simpa [LocalFractal.extreme, hq_bot] using hmid_pq.1)
        have hltR : bars[k].range.lo < (bars[(scanLocalFractals bars)[q].center]'(scan_center_lt (by omega))).range.lo := by
          rw [scan_middle_eq (t := q) (by omega)]
          simpa [LocalFractal.extreme, hq_bot] using hlt
        obtain ⟨b, hb_mem, hb_k, hbL, hbR, hb_ext⟩ :=
          exists_bottom_between_of_lo_lt hfree (by omega) (by omega) (scan_center_lt (t := q) (by omega)) hltL hltR
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hb_mem
        have hidx1 : p < idx := by
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with rfl | hlt'
          · omega
          · have := scan_mono_center hch hlt' (by omega); omega
        have hidx2 : idx < j := by
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with rfl | hlt'
          · have := scan_mono_center hch hq2 hj; omega
          · have := scan_mono_center hch hq2 hj; have := scan_mono_center hch hlt' hidx; omega
        exact not_lt_of_ge (le_trans (hq_min idx hidx1 hidx2 hb_k) hb_ext) hlt
      · by_contra hgt_p
        have hlt : (scanLocalFractals bars)[p].extreme < bars[k].range.hi := not_le.mp hgt_p
        have hk_ne_p : k ≠ (scanLocalFractals bars)[p].center := by
          intro heq
          have hlt' : (scanLocalFractals bars)[p].extreme <
              (bars[(scanLocalFractals bars)[p].center]'(scan_center_lt (by omega))).range.hi := by
            simpa [heq] using hlt
          rw [scan_middle_eq (t := p) (by omega)] at hlt'
          simp [LocalFractal.extreme, hp_top] at hlt'
        have hk_ne_q : k ≠ (scanLocalFractals bars)[q].center := by
          intro heq
          have hlt' : (scanLocalFractals bars)[p].extreme <
              (bars[(scanLocalFractals bars)[q].center]'(scan_center_lt (by omega))).range.hi := by
            simpa [heq] using hlt
          rw [scan_middle_eq (t := q) (by omega)] at hlt'
          exact lt_asymm hlt' (by simpa [LocalFractal.extreme, hp_top] using hmid_pq.2)
        have hgtL : (bars[(scanLocalFractals bars)[p].center]'(scan_center_lt (by omega))).range.hi < bars[k].range.hi := by
          rw [scan_middle_eq (t := p) (by omega)]
          simpa [LocalFractal.extreme, hp_top] using hlt
        have hgtR : (bars[(scanLocalFractals bars)[q].center]'(scan_center_lt (by omega))).range.hi < bars[k].range.hi := by
          rw [scan_middle_eq (t := q) (by omega)]
          exact lt_trans (by simpa [LocalFractal.extreme, hp_top] using hmid_pq.2) hlt
        obtain ⟨t, ht_mem, ht_k, htL, htR, ht_ext⟩ :=
          exists_top_between_of_hi_gt hfree (by omega) (by omega) (scan_center_lt (t := q) (by omega)) hgtL hgtR
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ht_mem
        have hidx1 : i < idx := by
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with rfl | hlt'
          · have := scan_mono_center hch hp1 (by omega); omega
          · have := scan_mono_center hch hp1 (by omega); have := scan_mono_center hch hlt' (by omega); omega
        have hidx2 : idx < j := by
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with rfl | hlt'
          · have := scan_mono_center hch hq2 hj; omega
          · have := scan_mono_center hch hq2 hj; have := scan_mono_center hch hlt' hidx; omega
        exact not_lt_of_ge (le_trans ht_ext (hp_max idx hidx1 hidx2 ht_k)) hlt
    exact ⟨by rw [hp_top, hq_bot]; simp, hsp.1, hsp.2.1, hsp.2.2.1,
      by simp only [hp_top, reduceCtorEq, ↓reduceIte]; exact hmid_pq,
      fun hreq => by simp only [hp_top, reduceCtorEq, ↓reduceIte]; exact hdisj_pq hreq,
      henv_pq⟩

/-- 细分边 3：`ValidPenPair r bars vs[q] vs[j]`。 -/
private theorem subdiv_edge_qj {r : PenRule} {bars : List (MergedBar P)}
    (hfree : IsInclusionFree bars)
    (hch : (scanLocalFractals bars).IsChain (ValidPenPair r bars))
    {i p q j : Nat} (hp1 : i < p) (hq1 : p < q) (hq2 : q < j) (hj : j < (scanLocalFractals bars).length)
    (hi_bot : (scanLocalFractals bars)[i].kind = .bottom)
    (hq_bot : (scanLocalFractals bars)[q].kind = .bottom)
    (hj_top : (scanLocalFractals bars)[j].kind = .top)
    (hvp_ij : ValidPenPair r bars (scanLocalFractals bars)[i] (scanLocalFractals bars)[j])
    (hq_min : ∀ t (_ : p < t) (_ : t < j), ((scanLocalFractals bars)[t]'(by omega)).kind = .bottom →
      (scanLocalFractals bars)[q].extreme ≤ ((scanLocalFractals bars)[t]'(by omega)).extreme) :
    ValidPenPair r bars (scanLocalFractals bars)[q] (scanLocalFractals bars)[j] := by
  have hstep_j : ValidPenPair r bars (scanLocalFractals bars)[j - 1] (scanLocalFractals bars)[j] := by
    have h := isChain_getElem hch (k := j - 1) (by omega)
    simpa [show j - 1 + 1 = j by omega] using h
  by_cases hqj : q + 1 = j
  · have h : q = j - 1 := by omega
    simpa [h] using hstep_j
  · have hj_prev_bot : (scanLocalFractals bars)[j - 1].kind = .bottom := by
      cases h : (scanLocalFractals bars)[j - 1].kind
      · exact absurd (h.trans hj_top.symm) hstep_j.1
      · rfl
    have hstep_q_next : ValidPenPair r bars (scanLocalFractals bars)[q] (scanLocalFractals bars)[q + 1] :=
      isChain_getElem hch (k := q) (by omega)
    have hq_next_top : (scanLocalFractals bars)[q + 1].kind = .top := by
      cases h : (scanLocalFractals bars)[q + 1].kind
      · rfl
      · exact absurd (hq_bot.trans h.symm) hstep_q_next.1
    have hsp := chain_trans_spacings hch hq2 hj
    have hij_ext := extreme_lt_of_validPenPair_bottom hvp_ij hi_bot
    have hmax_ij : max (scanLocalFractals bars)[i].extreme (scanLocalFractals bars)[j].extreme =
        (scanLocalFractals bars)[j].extreme := max_eq_right (le_of_lt hij_ext)
    have hq_next_env := validPenPair_env_at hvp_ij
      (c := (scanLocalFractals bars)[q + 1].center)
      (le_of_lt (scan_mono_center hch (u := i) (v := q + 1) (by omega) (by omega)))
      (le_of_lt (scan_mono_center hch (u := q + 1) (v := j) (by omega) hj))
      (scan_center_lt (t := q + 1) (by omega))
    rw [hmax_ij, scan_middle_eq (t := q + 1) (by omega)] at hq_next_env
    have hq_le_j1 := hq_min (j - 1) (by omega) (by omega) hj_prev_bot
    have hmid_qj : (scanLocalFractals bars)[q].middle.range.strictUp (scanLocalFractals bars)[j].middle.range := by
      have hm1 := hstep_j.2.2.2.2.1
      simp only [hj_prev_bot, ↓reduceIte, Bar.strictUp] at hm1
      have hm2 := hstep_q_next.2.2.2.2.1
      simp only [hq_bot, ↓reduceIte, Bar.strictUp] at hm2
      simp only [LocalFractal.extreme, hq_bot, hj_prev_bot, hj_top] at hq_le_j1 hq_next_env
      exact ⟨lt_of_le_of_lt hq_le_j1 hm1.1, lt_of_lt_of_le hm2.2 hq_next_env.2⟩
    have hdisj_qj : r.requireDisjointFractal = true →
        (scanLocalFractals bars)[q].range.strictUp (scanLocalFractals bars)[j].range := by
      intro hreq
      have hd1 := hstep_j.2.2.2.2.2.1 hreq
      simp only [hj_prev_bot, ↓reduceIte, Bar.strictUp] at hd1
      have hd2 := hstep_q_next.2.2.2.2.2.1 hreq
      simp only [hq_bot, ↓reduceIte, Bar.strictUp] at hd2
      have hhi_le : (scanLocalFractals bars)[q + 1].extreme ≤ (scanLocalFractals bars)[j].extreme := by
        simpa [LocalFractal.extreme, hq_next_top] using hq_next_env.2
      exact ⟨by rw [bottom_range_lo_eq_extreme hq_bot]
                exact lt_of_le_of_lt hq_le_j1 (by rw [← bottom_range_lo_eq_extreme hj_prev_bot]; exact hd1.1),
             by rw [top_range_hi_eq_extreme hj_top]
                exact lt_of_lt_of_le (by rw [← top_range_hi_eq_extreme hq_next_top]; exact hd2.2) hhi_le⟩
    have hqj_ext : (scanLocalFractals bars)[q].extreme < (scanLocalFractals bars)[j].extreme := by
      simp only [LocalFractal.extreme, hq_bot, hj_top]
      exact lt_of_lt_of_le hmid_qj.1 (scanLocalFractals bars)[j].middle.range.ordered
    have henv_qj : ((bars.drop (scanLocalFractals bars)[q].center).take
        ((scanLocalFractals bars)[j].center - (scanLocalFractals bars)[q].center + 1)).all
        (fun k => min (scanLocalFractals bars)[q].extreme (scanLocalFractals bars)[j].extreme ≤ k.range.lo &&
          k.range.hi ≤ max (scanLocalFractals bars)[q].extreme (scanLocalFractals bars)[j].extreme) = true := by
      apply env_all_of_forall (le_of_lt (scan_mono_center hch hq2 hj))
      intro k hk1 hk2 hk_len
      have hk_ij := validPenPair_env_at hvp_ij
        (le_trans (le_of_lt (scan_mono_center hch (by omega) (by omega))) hk1) hk2 hk_len
      rw [hmax_ij] at hk_ij
      rw [min_eq_left (le_of_lt hqj_ext), max_eq_right (le_of_lt hqj_ext)]
      refine ⟨?_, hk_ij.2⟩
      by_contra hlt_q
      have hlt : bars[k].range.lo < (scanLocalFractals bars)[q].extreme := not_le.mp hlt_q
      have hk_ne_q : k ≠ (scanLocalFractals bars)[q].center := by
        intro heq
        have hlt' : (bars[(scanLocalFractals bars)[q].center]'(scan_center_lt (by omega))).range.lo <
            (scanLocalFractals bars)[q].extreme := by simpa [heq] using hlt
        rw [scan_middle_eq (t := q) (by omega)] at hlt'
        simp [LocalFractal.extreme, hq_bot] at hlt'
      have hk_ne_j : k ≠ (scanLocalFractals bars)[j].center := by
        intro heq
        have hlt' : (bars[(scanLocalFractals bars)[j].center]'(scan_center_lt hj)).range.lo <
            (scanLocalFractals bars)[q].extreme := by simpa [heq] using hlt
        rw [scan_middle_eq (t := j) hj] at hlt'
        exact lt_asymm hlt' (by simpa [LocalFractal.extreme, hq_bot] using hmid_qj.1)
      have hltL : bars[k].range.lo < (bars[(scanLocalFractals bars)[q].center]'(scan_center_lt (by omega))).range.lo := by
        rw [scan_middle_eq (t := q) (by omega)]
        simpa [LocalFractal.extreme, hq_bot] using hlt
      have hltR : bars[k].range.lo < (bars[(scanLocalFractals bars)[j].center]'(scan_center_lt hj)).range.lo := by
        rw [scan_middle_eq (t := j) hj]
        exact lt_trans hlt (by simpa [LocalFractal.extreme, hq_bot] using hmid_qj.1)
      obtain ⟨b, hb_mem, hb_k, hbL, hbR, hb_ext⟩ :=
        exists_bottom_between_of_lo_lt hfree (by omega) (by omega) (scan_center_lt (t := j) hj) hltL hltR
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hb_mem
      have hidx1 : p < idx := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt'
        · have := scan_mono_center hch hq1 (by omega); omega
        · have := scan_mono_center hch hq1 (by omega); have := scan_mono_center hch hlt' (by omega); omega
      have hidx2 : idx < j := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt'
        · omega
        · have := scan_mono_center hch hlt' hidx; omega
      exact not_lt_of_ge (le_trans (hq_min idx hidx1 hidx2 hb_k) hb_ext) hlt
    exact ⟨by rw [hq_bot, hj_top]; simp, hsp.1, hsp.2.1, hsp.2.2.1,
      by simp only [hq_bot, ↓reduceIte]; exact hmid_qj,
      fun hreq => by simp only [hq_bot, ↓reduceIte]; exact hdisj_qj hreq,
      henv_qj⟩

/-- 核心细分引理（底起顶终，拼装三边）。 -/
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
  have hj_top : (scanLocalFractals bars)[j].kind = .top := by
    cases h : (scanLocalFractals bars)[j].kind
    · rfl
    · exact absurd (hi_bot.trans h.symm) hvp_ij.1
  have hparity_ij : i % 2 ≠ j % 2 := by
    have h := (chain_trans_spacings hch (i := i) (j := j) (by omega) hj).2.2.2
    intro heq; have hk := h.mpr heq; rw [hi_bot, hj_top] at hk; contradiction
  have hkind_of_mod : ∀ t (ht : t < (scanLocalFractals bars).length),
      (t % 2 = i % 2 → (scanLocalFractals bars)[t].kind = .bottom) ∧
      (t % 2 ≠ i % 2 → (scanLocalFractals bars)[t].kind = .top) := by
    intro t ht
    by_cases hti : t = i
    · subst hti; exact ⟨fun _ => hi_bot, fun h => absurd rfl h⟩
    · have hiff : (scanLocalFractals bars)[i].kind = (scanLocalFractals bars)[t].kind ↔ i % 2 = t % 2 := by
        rcases lt_or_gt_of_ne hti with hlt | hgt
        · have h1 := (chain_trans_spacings hch hlt (by omega)).2.2.2
          exact ⟨fun he => (h1.mp he.symm).symm, fun hm => (h1.mpr hm.symm).symm⟩
        · exact (chain_trans_spacings hch hgt ht).2.2.2
      constructor
      · intro hm; have := hiff.mpr hm.symm; rw [hi_bot] at this; exact this.symm
      · intro hm
        cases htk : (scanLocalFractals bars)[t].kind
        · rfl
        · exfalso; exact hm (hiff.mp (hi_bot.trans htk.symm)).symm
  have hex_top : ∃ t, ∃ ht : t < j, i < t ∧ ((scanLocalFractals bars)[t]'(by omega)).kind = .top :=
    ⟨i + 1, by omega, by omega, (hkind_of_mod (i + 1) (by omega)).2 (by omega)⟩
  obtain ⟨p, hp2, hp1, hp_top, hp_max⟩ := exists_max_idx_in_range hj .top hex_top
  have hp_mod : p % 2 ≠ i % 2 := by
    intro hm; have := (hkind_of_mod p (by omega)).1 hm; rw [hp_top] at this; contradiction
  have hex_bot : ∃ t, ∃ ht : t < j, p < t ∧ ((scanLocalFractals bars)[t]'(by omega)).kind = .bottom :=
    ⟨j - 1, by omega, by omega, (hkind_of_mod (j - 1) (by omega)).1 (by omega)⟩
  obtain ⟨q, hq2, hq1, hq_bot, hq_min⟩ := exists_min_idx_in_range hj .bottom hex_bot
  have hvp_ip := subdiv_edge_ip hfree hch hp1 hp2 hj hi_bot hp_top hvp_ij hp_max
  have hvp_pq := subdiv_edge_pq hfree hch hp1 hq1 hq2 hj hp_top hq_bot hp_max hq_min
  have hvp_qj := subdiv_edge_qj hfree hch hp1 hq1 hq2 hj hi_bot hq_bot hj_top hvp_ij hq_min
  have hmono_first : ∀ {u v : Nat} (huv : u < v) (hv : v < (scanLocalFractals bars).length),
      ((scanLocalFractals bars)[u]'(by omega)).first < (scanLocalFractals bars)[v].first := by
    intro u v huv hv; have := (chain_trans_spacings hch huv hv).1; omega
  have hp_int : (scanLocalFractals bars)[p] ∈
      (scanLocalFractals bars).filter (fun z => (scanLocalFractals bars)[i].first < z.first && z.first < (scanLocalFractals bars)[j].first) :=
    List.mem_filter.mpr ⟨List.getElem_mem (by omega), by
      simp [hmono_first hp1 (by omega), hmono_first hp2 hj]⟩
  have hq_int : (scanLocalFractals bars)[q] ∈
      (scanLocalFractals bars).filter (fun z => (scanLocalFractals bars)[i].first < z.first && z.first < (scanLocalFractals bars)[j].first) :=
    List.mem_filter.mpr ⟨List.getElem_mem (by omega), by
      simp [hmono_first (lt_trans hp1 hq1) (by omega), hmono_first hq2 hj]⟩
  exact ⟨(scanLocalFractals bars)[p], hp_int, hvp_ip, (scanLocalFractals bars)[q], hq_int, hvp_pq, hvp_qj⟩

private theorem isChain_dual_iff_aux (r : PenRule) (bars : List (MergedBar P)) (xs : List (LocalFractal P)) :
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

/-- 一般细分引理（经序对偶秒证顶起分支）。 -/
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
    have hiD : ((scanLocalFractals (bars.map dualMergedBar))[i]'(by omega)).kind = .bottom := by
      rw [hget_i]; simp [dualLocalFractal, flipKind, hi]
    have hvpD : ValidPenPair r (bars.map dualMergedBar)
        ((scanLocalFractals (bars.map dualMergedBar))[i]'(by omega))
        ((scanLocalFractals (bars.map dualMergedBar))[j]'hjD) := by
      rw [hget_i, hget_j]
      exact (validPenPair_dual r bars _ _).mpr hvp_ij
    obtain ⟨xD, hxD_int, hixD, yD, hyD_int, hxyD, hyjD⟩ :=
      exists_subdiv_bottom hfreeD hchD hij hjD hiD hvpD
    rw [hget_i] at hixD
    rw [hget_j] at hyjD
    rw [hget_i, hget_j, scanLocalFractals_dual, List.filter_map] at hxD_int hyD_int
    obtain ⟨x, hx_int, rfl⟩ := List.mem_map.mp hxD_int
    obtain ⟨y, hy_int, rfl⟩ := List.mem_map.mp hyD_int
    exact ⟨x, hx_int, (validPenPair_dual r bars _ _).mp hixD,
           y, hy_int, (validPenPair_dual r bars _ _).mp hxyD,
           (validPenPair_dual r bars _ _).mp hyjD⟩

/-! ## 第四部分：唯一性定理（同时覆盖第 5 项 T-U1-2 与第 6 项 R-10） -/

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
        dsimp only
        intro h
        obtain ⟨u, hu, hxu, v, hv, huv, hvb⟩ := h
        have h1 := hsub u hu
        simp only [Bool.and_eq_true, not_and] at h1
        have h2 := h1 (decide_eq_true hxu)
        have hvb' : ValidPenPair r bars v b := hvb
        exact h2 (List.any_eq_true.mpr ⟨v, hv, by rw [decide_eq_true huv, decide_eq_true hvb']; rfl⟩)
    | succ k' =>
      exact ih (some x) hsat.2 k' (by simpa using hk)

private theorem sublist_index_step {vs : List (LocalFractal P)} :
    ∀ {xs : List (LocalFractal P)}, xs.Sublist vs →
      ∀ (k : Nat) (hk : k < xs.length),
        ∃ idx, ∃ hidx : idx < vs.length, vs[idx]'hidx = xs[k] := by
  intro xs hsub k hk
  have hmem : xs[k] ∈ vs := hsub.subset (List.getElem_mem hk)
  obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
  exact ⟨idx, hidx, heq⟩

private theorem idx_lt_of_first_lt {vs : List (LocalFractal P)}
    (hpw : vs.Pairwise (fun a b => a.first < b.first))
    {i j : Nat} (hi : i < vs.length) (hj : j < vs.length)
    (hlt : vs[i].first < vs[j].first) : i < j := by
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with rfl | hgt
  · exact Nat.lt_irrefl _ hlt
  · have h2 := (List.pairwise_iff_getElem.mp hpw) j i hj hi hgt
    omega

/-- 回答 #2560 第 5 项（T-U1-2）与第 6 项（R-10）的统一条件唯一性主定理：
对任意线性序价格类型、任意笔规则 `r`（无论 `r.requireDisjointFractal` 为 `false` 还是 `true`）
与合并 K 线列 `bars`，前提为无包含 `Chan.Defs.Base.IsInclusionFree bars` 且全表
`Chan.Defs.Base.scanLocalFractals bars` 相邻两两满足 `Chan.Defs.Base.ValidPenPair`；
结论是旧版分解谓词 `Chan.Proofs.PenInvariantsOldDecomp.ValidPenDecompOld`（旧 S）与主干强化谓词
`Chan.Defs.Base.ValidPenDecomp`（S⁺）的唯一解均为全表，全表满足 S⁺，且任意破平策略下
`Chan.Defs.Base.penPivots` 的输出均为全表。
引用主干声明 `Chan.Defs.Base.IsInclusionFree`、`Chan.Defs.Base.scanLocalFractals`、
`Chan.Defs.Base.ValidPenPair`、`Chan.Defs.Base.ValidPenDecomp` 与 `Chan.Defs.Base.penPivots`。 -/
theorem tu12_r10_unique_decomp_any_rule (r : PenRule) (bars : List (MergedBar P))
    (hfree : IsInclusionFree bars)
    (hch : (scanLocalFractals bars).IsChain (ValidPenPair r bars)) :
    (∀ xs, ValidPenDecompOld r bars xs ↔ xs = scanLocalFractals bars) ∧
    (∀ xs, ValidPenDecomp r bars xs ↔ xs = scanLocalFractals bars) ∧
    ValidPenDecomp r bars (scanLocalFractals bars) ∧
    (∀ tie, penPivots r bars tie = scanLocalFractals bars) := by
  have hpw := scanLocalFractals_pairwise_first bars
  have honly : ∀ xs, ValidPenDecompOld r bars xs → xs = scanLocalFractals bars := by
    intro xs ⟨hsub, hxch, hne, hsat⟩
    by_cases hvs_nil : scanLocalFractals bars = []
    · rw [hvs_nil] at hsub ⊢
      exact List.sublist_nil.mp hsub
    · have hxs_ne : xs ≠ [] := by
        intro hnil
        have h1 := hne (by simp [hnil])
        exact hvs_nil (List.isEmpty_iff.mp h1)
      have hxs_pos : 0 < xs.length := List.length_pos_iff.mpr hxs_ne
      have hvs_pos : 0 < (scanLocalFractals bars).length := List.length_pos_iff.mpr hvs_nil
      have hhead_eq : xs[0] = (scanLocalFractals bars)[0] := by
        obtain ⟨idx, hidx, hget⟩ := sublist_index_step hsub 0 hxs_pos
        cases idx with
        | zero => exact hget.symm
        | succ idx' =>
          exfalso
          have hprev_vp : ValidPenPair r bars (scanLocalFractals bars)[idx']
              (scanLocalFractals bars)[idx' + 1] :=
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
            exact hsat.1.1.1.1 (scanLocalFractals bars)[idx'] (List.getElem_mem (by omega))
              (decide_eq_true hprev_vp)
      have hprefix : ∀ (k : Nat) (hk : k < xs.length),
          ∃ hkv : k < (scanLocalFractals bars).length, xs[k] = (scanLocalFractals bars)[k] := by
        intro k
        induction k with
        | zero => intro _; exact ⟨hvs_pos, hhead_eq⟩
        | succ k ih =>
          intro hk
          obtain ⟨hkv, hprev_eq⟩ := ih (by omega)
          obtain ⟨j, hj, hget_j⟩ := sublist_index_step hsub (k + 1) hk
          have hvp_kj : ValidPenPair r bars (scanLocalFractals bars)[k] (scanLocalFractals bars)[j] := by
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
      have hlen_eq : xs.length = (scanLocalFractals bars).length := by
        obtain ⟨hlv, hlast_eq⟩ := hprefix (xs.length - 1) (by omega)
        by_contra hne_len
        have hlt_len : xs.length < (scanLocalFractals bars).length := by
          have := hsub.length_le; omega
        have hnext_vp : ValidPenPair r bars (scanLocalFractals bars)[xs.length - 1]
            (scanLocalFractals bars)[xs.length] := by
          have h := isChain_getElem hch (k := xs.length - 1) (by omega)
          simpa [show xs.length - 1 + 1 = xs.length by omega] using h
        have hlast_opt : xs.getLast? = some xs[xs.length - 1] := by
          rw [List.getLast?_eq_getElem?]
          exact List.getElem?_eq_getElem (by omega)
        rw [hlast_eq] at hlast_opt
        exact satOld_tail_no_append xs none hsat (scanLocalFractals bars)[xs.length - 1] hlast_opt
          (scanLocalFractals bars)[xs.length] (List.getElem_mem hlt_len) hnext_vp
      exact List.ext_getElem hlen_eq (fun k hk _ => (hprefix k hk).2)
  have hparse_eq : ∀ tie, penPivots r bars tie = scanLocalFractals bars := fun tie =>
    honly (penPivots r bars tie) (inv1_validPenDecompOld r bars tie)
  have hvs_sat_plus : ValidPenDecomp r bars (scanLocalFractals bars) := by
    rw [← hparse_eq .preferEarlier]
    exact inv1_validPenDecomp r bars .preferEarlier
  have hvs_sat_old : ValidPenDecompOld r bars (scanLocalFractals bars) :=
    validPenDecompOld_of_validPenDecomp r bars (scanLocalFractals bars) hvs_sat_plus
  refine ⟨?_, ?_, hvs_sat_plus, hparse_eq⟩
  · intro xs
    exact ⟨honly xs, fun h => h ▸ hvs_sat_old⟩
  · intro xs
    exact ⟨fun h => honly xs (validPenDecompOld_of_validPenDecomp r bars xs h),
           fun h => h ▸ hvs_sat_plus⟩

/-- 回答 #2560 第 5 项（T-U1-2）：
前提为不相交开关 `r.requireDisjointFractal = false`、无包含 `Chan.Defs.Base.IsInclusionFree bars`、
以及全表 `Chan.Defs.Base.scanLocalFractals bars` 相邻两两满足 `Chan.Defs.Base.ValidPenPair`；
结论是满足旧版分解谓词 `Chan.Proofs.PenInvariantsOldDecomp.ValidPenDecompOld`（旧 S）的分解恰为全表，
且全表满足主干强化谓词 `Chan.Defs.Base.ValidPenDecomp`（S⁺）。
引用主干声明 `Chan.Defs.Base.PenRule.requireDisjointFractal`、`Chan.Defs.Base.IsInclusionFree`、
`Chan.Defs.Base.scanLocalFractals`、`Chan.Defs.Base.ValidPenPair` 与 `Chan.Defs.Base.ValidPenDecomp`。 -/
theorem item5_tu12_unique_decomp (r : PenRule) (bars : List (MergedBar P))
    (_hdisj : r.requireDisjointFractal = false)
    (hfree : IsInclusionFree bars)
    (hch : (scanLocalFractals bars).IsChain (ValidPenPair r bars)) :
    (∀ xs, ValidPenDecompOld r bars xs ↔ xs = scanLocalFractals bars) ∧
    ValidPenDecomp r bars (scanLocalFractals bars) := by
  have h := tu12_r10_unique_decomp_any_rule r bars hfree hch
  exact ⟨h.1, h.2.2.1⟩

/-- 回答 #2560 第 6 项（R-10）：
前提为不相交开关 `r.requireDisjointFractal = true`、无包含 `Chan.Defs.Base.IsInclusionFree bars`、
以及全表 `Chan.Defs.Base.scanLocalFractals bars` 相邻两两满足 `Chan.Defs.Base.ValidPenPair`；
结论是旧版分解谓词 `Chan.Proofs.PenInvariantsOldDecomp.ValidPenDecompOld`（旧 S）与主干强化谓词
`Chan.Defs.Base.ValidPenDecomp`（S⁺）的唯一解均恰为全表，且全表满足 S⁺。
引用主干声明 `Chan.Defs.Base.PenRule.requireDisjointFractal`、`Chan.Defs.Base.IsInclusionFree`、
`Chan.Defs.Base.scanLocalFractals`、`Chan.Defs.Base.ValidPenPair` 与 `Chan.Defs.Base.ValidPenDecomp`。 -/
theorem item6_r10_unique_decomp_disjoint (r : PenRule) (bars : List (MergedBar P))
    (_hdisj : r.requireDisjointFractal = true)
    (hfree : IsInclusionFree bars)
    (hch : (scanLocalFractals bars).IsChain (ValidPenPair r bars)) :
    (∀ xs, ValidPenDecompOld r bars xs ↔ xs = scanLocalFractals bars) ∧
    (∀ xs, ValidPenDecomp r bars xs ↔ xs = scanLocalFractals bars) ∧
    ValidPenDecomp r bars (scanLocalFractals bars) := by
  have h := tu12_r10_unique_decomp_any_rule r bars hfree hch
  exact ⟨h.1, h.2.1, h.2.2.1⟩


end Chan.Proofs.PenInvariantsUniqueness
