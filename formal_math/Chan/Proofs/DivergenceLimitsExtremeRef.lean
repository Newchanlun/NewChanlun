module

public import Chan.Defs.Dynamics.Divergence
public import Chan.Proofs.RealEndpoints
import Mathlib.Tactic.Linarith

/-!
# #2556 第 1 处：创新极值的参照集候选读法与出核关系定理

本模块承载票 #2556 第 1 处（创新极值的参照集，对应 #2322 K-3）与出核关系的一般性定理，
以及这些定理陈述所引用的带参数候选定义。

## 候选定义的放置说明

按 `formal_math/verification/runner/run.py` 的导入道规则，`Chan.Proofs.*` 只能导入基础层与证明层，
不得导入 `ChanTest.*`。因此，被一般性定理陈述直接引用的四种参照集候选定义
（`Chan.Proofs.DivergenceLimitsExtremeRef.ExtremeRefKind`、
`Chan.Proofs.DivergenceLimitsExtremeRef.makesNewExtremeWith`、
`Chan.Proofs.DivergenceLimitsExtremeRef.passesWith`）与窗口极值出核辅助谓词
（`Chan.Proofs.DivergenceLimitsExtremeRef.windowExtremeExitsCore`）放置在本证明命名空间内，
不放进 `Chan/Defs/`，不属于主干受锁声明。

## 教义口径（以 #2556 结论为准）

1. 四种参照集读法并列：仅前一比较段（C1，主干现行 `Chan.Defs.Dynamics.MakesNewExtreme`）、
   两比较段之间的闭跨度（C2）、前一比较段加中枢覆盖范围（C3）、自本走势起点起（C4）。
   正文 `037:20` 未选定其中一种，四种读法并列登记，主干现行定义不改。
2. 蕴含与充分一致域：无条件成立 `C3 → C1`、`C2 → C1`、`C4 → C2`；
   当中枢覆盖落在相应参照跨度内时，`C2 → C3` 与 `C4 → C3` 成立；
   无锚时 `C1 = C3`，走势起点不早于前比较段起点时 `C2 = C4`，
   前段与锚覆盖逐点填满闭跨度且锚覆盖在内时 `C2 = C3`，
   前段沿比较方向支配整个参照跨度且锚覆盖在内时四档一致。上述一致定理均为充分条件。
3. 镜像与因果：四档均满足价格取负与方向翻转的镜像等变性；
   C1、C2、C4 无条件满足前缀因果性；C3 在锚覆盖右端不越过后段右端时满足前缀因果性
   （该条件是充分条件，无该条件时在抽象窗口上存在反例）。
4. 出核关系：各正向定理均附具体前提（锚覆盖、首成核段观测与包含、或前段达到核沿），
   由窗口极值出核推至收束端价出核 `Chan.Defs.Signal.firstExit` 另需收束端价取到该方向极值。
   对应的分离见证及两类出核反例见 `ChanTest.Fm2556ExtremeRefWitnesses`。
-/

@[expose] public section

namespace Chan.Proofs.DivergenceLimitsExtremeRef

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry

/-- #2556 研究的创新极值参照集四种候选读法枚举，未落地为主干定义。
主干现行的是 `Chan.Defs.Dynamics.MakesNewExtreme`（对应 `.earlierOnly`，
与主干逐定义相等见 `Chan.Proofs.DivergenceLimitsExtremeRef.makesNewExtremeWith_earlierOnly_eq`）。
四种读法在 #2556 结论中并列登记，正文未选定其一。 -/
inductive ExtremeRefKind where
  /-- C1：仅比较前一比较段 `w.earlier`（对应主干现行 `Chan.Defs.Dynamics.MakesNewExtreme`）。 -/
  | earlierOnly
  /-- C2：比较两比较段之间的闭跨度 `[w.earlier.first, w.later.first]`。 -/
  | betweenSegments
  /-- C3：同时比较前一比较段 `w.earlier` 与中枢覆盖范围 `anchor.1`（若有锚）。 -/
  | earlierAndCover
  /-- C4：比较自本走势起点至后段起点的闭跨度 `[min trendStart w.earlier.first, w.later.first]`。 -/
  | sinceTrendStart
  deriving DecidableEq

/-- #2556 研究的创新极值参照集参数化候选读法，未落地为主干定义。
主干现行的是 `Chan.Defs.Dynamics.MakesNewExtreme`；其与 `.earlierOnly` 分支逐定义相等，
见 `Chan.Proofs.DivergenceLimitsExtremeRef.makesNewExtremeWith_earlierOnly_eq`。
参数 `trendStart` 为本走势在原始价格坐标中的起点（仅 `.sinceTrendStart` 分支使用）。 -/
def makesNewExtremeWith (kind : ExtremeRefKind) (trendStart : Nat)
    (h : List ℚ) (side : Dir) (w : ForceWindow) : Bool :=
  match kind with
  | .earlierOnly =>
    MakesNewExtreme h side w.earlier w.later
  | .betweenSegments =>
    let ref : Span := ⟨w.earlier.first, w.later.first, le_trans w.earlier.ordered w.ordered⟩
    MakesNewExtreme h side ref w.later
  | .earlierAndCover =>
    MakesNewExtreme h side w.earlier w.later &&
      match w.anchor with
      | some (cov, _) => MakesNewExtreme h side cov w.later
      | none => true
  | .sinceTrendStart =>
    let s := min trendStart w.earlier.first
    let ref : Span := ⟨s, w.later.first, le_trans (Nat.min_le_right _ _) (le_trans w.earlier.ordered w.ordered)⟩
    MakesNewExtreme h side ref w.later

/-- #2556 研究的比较窗通过谓词参数化候选读法，未落地为主干定义。
主干现行的是 `Chan.Defs.Dynamics.DivGeometry.passes`；其与 `.earlierOnly` 分支逐定义相等，
见 `Chan.Proofs.DivergenceLimitsExtremeRef.passesWith_earlierOnly_eq`。 -/
def passesWith (kind : ExtremeRefKind) (trendStart : Nat)
    (mode : ForceCompareMode) (spec : ForceSpec) (h : List ℚ) (side : Dir)
    (w : ForceWindow) : Bool :=
  matchesWindow spec.window w && makesNewExtremeWith kind trendStart h side w &&
    forceWeaker mode spec h side

/-- C1（`.earlierOnly`）与主干现行 `Chan.Defs.Dynamics.MakesNewExtreme` 逐定义相等。 -/
theorem makesNewExtremeWith_earlierOnly_eq (trendStart : Nat) (h : List ℚ) (side : Dir) (w : ForceWindow) :
    makesNewExtremeWith .earlierOnly trendStart h side w = MakesNewExtreme h side w.earlier w.later :=
  rfl

/-- C1（`.earlierOnly`）下 `Chan.Proofs.DivergenceLimitsExtremeRef.passesWith` 与主干现行
`Chan.Defs.Dynamics.DivGeometry.passes` 逐定义相等。 -/
theorem passesWith_earlierOnly_eq (trendStart : Nat) (mode : ForceCompareMode)
    (spec : ForceSpec) (h : List ℚ) (side : Dir) (w : ForceWindow) :
    passesWith .earlierOnly trendStart mode spec h side w = passes mode spec h side w :=
  rfl

/-! ### 基础引理：`samples`、`bounds?` 与 `MakesNewExtreme` 的刻画 -/

private theorem samples_nonempty_of_lt (h : List ℚ) (w : Span) (hw : w.last < h.length) :
    samples h w ≠ [] := by
  intro heq
  have hlen : (samples h w).length = 0 := by simp [heq]
  simp only [samples, List.extract_eq_take_drop, List.length_take, List.length_drop] at hlen
  have hord := w.ordered
  omega

private theorem mem_samples_iff (h : List ℚ) (w : Span) (_hw : w.last < h.length) (x : ℚ) :
    x ∈ samples h w ↔ ∃ k, w.first ≤ k ∧ k ≤ w.last ∧ h[k]? = some x := by
  constructor
  · intro hx
    rw [samples, List.extract_eq_take_drop, List.mem_iff_getElem?] at hx
    obtain ⟨i, hi⟩ := hx
    rw [List.getElem?_take] at hi
    split at hi
    · rw [List.getElem?_drop] at hi
      refine ⟨w.first + i, Nat.le_add_right _ _, by omega, hi⟩
    · simp at hi
  · rintro ⟨k, hk1, hk2, hget⟩
    rw [samples, List.extract_eq_take_drop, List.mem_iff_getElem?]
    refine ⟨k - w.first, ?_⟩
    rw [List.getElem?_take]
    have hlt : k - w.first < w.last + 1 - w.first := by omega
    simp only [hlt, ↓reduceIte, List.getElem?_drop]
    have hadd : w.first + (k - w.first) = k := by omega
    rw [hadd]
    exact hget

private theorem list_min?_eq_some_of_ne_nil (l : List ℚ) (hne : l ≠ []) :
    ∃ m, l.min? = some m := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t =>
    simp [List.min?]

private theorem list_max?_eq_some_of_ne_nil (l : List ℚ) (hne : l ≠ []) :
    ∃ m, l.max? = some m := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t =>
    simp [List.max?]

private theorem foldl_min_le_and_mem (l : List ℚ) (acc : ℚ) :
    let m := l.foldl min acc
    (m = acc ∨ m ∈ l) ∧ m ≤ acc ∧ ∀ x ∈ l, m ≤ x := by
  induction l generalizing acc with
  | nil =>
    exact ⟨Or.inl rfl, le_refl _, by simp⟩
  | cons a t ih =>
    simp only [List.foldl_cons]
    obtain ⟨hmem, hle, hall⟩ := ih (min acc a)
    refine ⟨?_, le_trans hle (min_le_left _ _), ?_⟩
    · rcases hmem with heq | hin
      · rcases min_choice acc a with h | h
        · exact Or.inl (heq.trans h)
        · exact Or.inr (List.mem_cons.mpr (Or.inl (heq.trans h)))
      · exact Or.inr (List.mem_cons.mpr (Or.inr hin))
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact le_trans hle (min_le_right _ _)
      · exact hall x hxt

private theorem foldl_max_ge_and_mem (l : List ℚ) (acc : ℚ) :
    let m := l.foldl max acc
    (m = acc ∨ m ∈ l) ∧ acc ≤ m ∧ ∀ x ∈ l, x ≤ m := by
  induction l generalizing acc with
  | nil =>
    exact ⟨Or.inl rfl, le_refl _, by simp⟩
  | cons a t ih =>
    simp only [List.foldl_cons]
    obtain ⟨hmem, hge, hall⟩ := ih (max acc a)
    refine ⟨?_, le_trans (le_max_left _ _) hge, ?_⟩
    · rcases hmem with heq | hin
      · rcases max_choice acc a with h | h
        · exact Or.inl (heq.trans h)
        · exact Or.inr (List.mem_cons.mpr (Or.inl (heq.trans h)))
      · exact Or.inr (List.mem_cons.mpr (Or.inr hin))
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact le_trans (le_max_right _ _) hge
      · exact hall x hxt

private theorem list_min?_props {l : List ℚ} {m : ℚ} (hm : l.min? = some m) :
    m ∈ l ∧ ∀ x ∈ l, m ≤ x := by
  cases l with
  | nil => simp [List.min?] at hm
  | cons a t =>
    simp only [List.min?, Option.some.injEq] at hm
    subst hm
    obtain ⟨hmem, hle, hall⟩ := foldl_min_le_and_mem t a
    refine ⟨?_, ?_⟩
    · rcases hmem with heq | hin
      · exact List.mem_cons.mpr (Or.inl heq)
      · exact List.mem_cons.mpr (Or.inr hin)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact hle
      · exact hall x hxt

private theorem list_max?_props {l : List ℚ} {m : ℚ} (hm : l.max? = some m) :
    m ∈ l ∧ ∀ x ∈ l, x ≤ m := by
  cases l with
  | nil => simp [List.max?] at hm
  | cons a t =>
    simp only [List.max?, Option.some.injEq] at hm
    subst hm
    obtain ⟨hmem, hge, hall⟩ := foldl_max_ge_and_mem t a
    refine ⟨?_, ?_⟩
    · rcases hmem with heq | hin
      · exact List.mem_cons.mpr (Or.inl heq)
      · exact List.mem_cons.mpr (Or.inr hin)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact hge
      · exact hall x hxt

private theorem bounds?_eq_some_iff (h : List ℚ) (w : Span) (lo hi : ℚ) :
    bounds? h w = some (lo, hi) ↔
      w.last < h.length ∧ (samples h w).min? = some lo ∧ (samples h w).max? = some hi := by
  unfold bounds?
  by_cases hge : w.last ≥ h.length
  · simp [hge, Nat.not_lt.mpr hge]
  · have hlt : w.last < h.length := Nat.lt_of_not_le hge
    simp only [hge, ↓reduceIte, hlt, true_and, bind, Option.bind, pure]
    cases hmin : (samples h w).min? with
    | none => simp
    | some a =>
      cases hmax : (samples h w).max? with
      | none => simp
      | some b =>
        simp only [Option.some.injEq, Prod.mk.injEq]

private theorem bounds?_some_of_lt (h : List ℚ) (w : Span) (hw : w.last < h.length) :
    ∃ lo hi, bounds? h w = some (lo, hi) := by
  have hne : samples h w ≠ [] := samples_nonempty_of_lt h w hw
  obtain ⟨lo, hlo⟩ := list_min?_eq_some_of_ne_nil (samples h w) hne
  obtain ⟨hi, hhi⟩ := list_max?_eq_some_of_ne_nil (samples h w) hne
  exact ⟨lo, hi, (bounds?_eq_some_iff h w lo hi).mpr ⟨hw, hlo, hhi⟩⟩

private theorem makesNewExtreme_iff_forall (h : List ℚ) (side : Dir) (a c : Span) :
    MakesNewExtreme h side a c = true ↔
      a.last < h.length ∧ c.last < h.length ∧
      ∃ y ∈ samples h c, ∀ x ∈ samples h a, ahead side y x = true := by
  unfold MakesNewExtreme
  constructor
  · intro htrue
    cases ha : bounds? h a with
    | none => simp [ha] at htrue
    | some pa =>
      cases hc : bounds? h c with
      | none => simp [ha, hc] at htrue
      | some pc =>
        simp only [ha, hc] at htrue
        obtain ⟨hal, hamin, hamax⟩ := (bounds?_eq_some_iff h a pa.1 pa.2).mp ha
        obtain ⟨hcl, hcmin, hcmax⟩ := (bounds?_eq_some_iff h c pc.1 pc.2).mp hc
        refine ⟨hal, hcl, ?_⟩
        cases side with
        | up =>
          simp only [ahead, extremum, decide_eq_true_eq] at htrue ⊢
          refine ⟨pc.2, (list_max?_props hcmax).1, fun x hx => ?_⟩
          exact lt_of_le_of_lt ((list_max?_props hamax).2 x hx) htrue
        | down =>
          simp only [ahead, extremum, decide_eq_true_eq] at htrue ⊢
          refine ⟨pc.1, (list_min?_props hcmin).1, fun x hx => ?_⟩
          exact lt_of_lt_of_le htrue ((list_min?_props hamin).2 x hx)
  · rintro ⟨hal, hcl, y, hy, hall⟩
    obtain ⟨alo, ahi, ha⟩ := bounds?_some_of_lt h a hal
    obtain ⟨clo, chi, hc⟩ := bounds?_some_of_lt h c hcl
    rw [ha, hc]
    obtain ⟨_, hamin, hamax⟩ := (bounds?_eq_some_iff h a alo ahi).mp ha
    obtain ⟨_, hcmin, hcmax⟩ := (bounds?_eq_some_iff h c clo chi).mp hc
    cases side with
    | up =>
      simp only [ahead, extremum, decide_eq_true_eq] at hall ⊢
      have hyhi : y ≤ chi := (list_max?_props hcmax).2 y hy
      have hahi : ahi < y := hall ahi (list_max?_props hamax).1
      exact lt_of_lt_of_le hahi hyhi
    | down =>
      simp only [ahead, extremum, decide_eq_true_eq] at hall ⊢
      have hcloy : clo ≤ y := (list_min?_props hcmin).2 y hy
      have hylo : y < alo := hall alo (list_min?_props hamin).1
      exact lt_of_le_of_lt hcloy hylo

/-- 参照跨度单调性：若 `Chan.Defs.Dynamics.SpanWithin a₁ a₂`，则对 `a₂` 满足
`Chan.Defs.Dynamics.MakesNewExtreme` 蕴含对 `a₁` 亦满足。 -/
theorem makesNewExtreme_mono_ref (h : List ℚ) (side : Dir) (a₁ a₂ c : Span)
    (hsub : SpanWithin a₁ a₂)
    (h2 : MakesNewExtreme h side a₂ c = true) :
    MakesNewExtreme h side a₁ c = true := by
  rw [makesNewExtreme_iff_forall] at h2 ⊢
  obtain ⟨ha2, hc, y, hy, hall⟩ := h2
  have ha1 : a₁.last < h.length := lt_of_le_of_lt hsub.2 ha2
  refine ⟨ha1, hc, y, hy, fun x hx => hall x ?_⟩
  rw [mem_samples_iff h a₁ ha1] at hx
  obtain ⟨k, hk1, hk2, hget⟩ := hx
  rw [mem_samples_iff h a₂ ha2]
  exact ⟨k, le_trans hsub.1 hk1, le_trans hk2 hsub.2, hget⟩

/-! ### 单调蕴含链定理 -/

/-- C3（`.earlierAndCover`）无条件蕴含 C1（`.earlierOnly`）。 -/
theorem c3_imp_c1 (trendStart : Nat) (h : List ℚ) (side : Dir) (w : ForceWindow) :
    makesNewExtremeWith .earlierAndCover trendStart h side w = true →
    makesNewExtremeWith .earlierOnly trendStart h side w = true := by
  intro h3
  simp only [makesNewExtremeWith, Bool.and_eq_true] at h3 ⊢
  exact h3.1

/-- C2（`.betweenSegments`）无条件蕴含 C1（`.earlierOnly`）。 -/
theorem c2_imp_c1 (trendStart : Nat) (h : List ℚ) (side : Dir) (w : ForceWindow) :
    makesNewExtremeWith .betweenSegments trendStart h side w = true →
    makesNewExtremeWith .earlierOnly trendStart h side w = true := by
  intro h2
  exact makesNewExtreme_mono_ref h side w.earlier
    ⟨w.earlier.first, w.later.first, le_trans w.earlier.ordered w.ordered⟩ w.later
    ⟨le_refl _, w.ordered⟩ h2

/-- C4（`.sinceTrendStart`）无条件蕴含 C2（`.betweenSegments`）。 -/
theorem c4_imp_c2 (trendStart : Nat) (h : List ℚ) (side : Dir) (w : ForceWindow) :
    makesNewExtremeWith .sinceTrendStart trendStart h side w = true →
    makesNewExtremeWith .betweenSegments trendStart h side w = true := by
  intro h4
  exact makesNewExtreme_mono_ref h side
    ⟨w.earlier.first, w.later.first, le_trans w.earlier.ordered w.ordered⟩
    ⟨min trendStart w.earlier.first, w.later.first,
      le_trans (Nat.min_le_right _ _) (le_trans w.earlier.ordered w.ordered)⟩ w.later
    ⟨Nat.min_le_right _ _, le_refl _⟩ h4

/-- 当锚覆盖落在 `[w.earlier.first, w.later.first]` 之内（或无锚）时，C2 蕴含 C3。 -/
theorem c2_imp_c3_of_cover_within (trendStart : Nat) (h : List ℚ) (side : Dir) (w : ForceWindow)
    (hcov : ∀ cov core, w.anchor = some (cov, core) →
      w.earlier.first ≤ cov.first ∧ cov.last ≤ w.later.first) :
    makesNewExtremeWith .betweenSegments trendStart h side w = true →
    makesNewExtremeWith .earlierAndCover trendStart h side w = true := by
  intro h2
  simp only [makesNewExtremeWith, Bool.and_eq_true]
  refine ⟨c2_imp_c1 trendStart h side w h2, ?_⟩
  cases hanc : w.anchor with
  | none => rfl
  | some pair =>
    obtain ⟨cov, core⟩ := pair
    have hsub := hcov cov core hanc
    exact makesNewExtreme_mono_ref h side cov
      ⟨w.earlier.first, w.later.first, le_trans w.earlier.ordered w.ordered⟩ w.later hsub h2

/-- 当锚覆盖落在 `[min trendStart w.earlier.first, w.later.first]` 之内（或无锚）时，C4 蕴含 C3。
无该覆盖包含前提时，抽象窗口上 C4 不蕴含 C3。 -/
theorem c4_imp_c3_of_cover_within (trendStart : Nat) (h : List ℚ) (side : Dir) (w : ForceWindow)
    (hcov : ∀ cov core, w.anchor = some (cov, core) →
      min trendStart w.earlier.first ≤ cov.first ∧ cov.last ≤ w.later.first) :
    makesNewExtremeWith .sinceTrendStart trendStart h side w = true →
    makesNewExtremeWith .earlierAndCover trendStart h side w = true := by
  intro h4
  simp only [makesNewExtremeWith, Bool.and_eq_true]
  refine ⟨c2_imp_c1 trendStart h side w (c4_imp_c2 trendStart h side w h4), ?_⟩
  cases hanc : w.anchor with
  | none => rfl
  | some pair =>
    obtain ⟨cov, core⟩ := pair
    have hsub := hcov cov core hanc
    exact makesNewExtreme_mono_ref h side cov
      ⟨min trendStart w.earlier.first, w.later.first,
        le_trans (Nat.min_le_right _ _) (le_trans w.earlier.ordered w.ordered)⟩
      w.later hsub h4

/-! ### 充分一致域定理 -/

/-- 充分一致域：无锚窗口（`w.anchor = none`）上 C3 与 C1 相等。 -/
theorem c1_eq_c3_of_no_anchor (trendStart : Nat) (h : List ℚ) (side : Dir) (w : ForceWindow)
    (hnone : w.anchor = none) :
    makesNewExtremeWith .earlierAndCover trendStart h side w =
    makesNewExtremeWith .earlierOnly trendStart h side w := by
  simp [makesNewExtremeWith, hnone]

/-- 充分一致域：当 `w.earlier.first ≤ trendStart` 时，C4 与 C2 相等。 -/
theorem c2_eq_c4_of_trendStart_ge (trendStart : Nat) (h : List ℚ) (side : Dir) (w : ForceWindow)
    (hge : w.earlier.first ≤ trendStart) :
    makesNewExtremeWith .sinceTrendStart trendStart h side w =
    makesNewExtremeWith .betweenSegments trendStart h side w := by
  apply Bool.eq_iff_iff.mpr
  refine ⟨c4_imp_c2 trendStart h side w, fun h2 => ?_⟩
  exact makesNewExtreme_mono_ref h side
    ⟨min trendStart w.earlier.first, w.later.first,
      le_trans (Nat.min_le_right _ _) (le_trans w.earlier.ordered w.ordered)⟩
    ⟨w.earlier.first, w.later.first, le_trans w.earlier.ordered w.ordered⟩ w.later
    ⟨by change w.earlier.first ≤ min trendStart w.earlier.first; omega, le_refl _⟩ h2

/-- 闭右端去重充分条件：当 `w.earlier.first < w.later.first` 且后段推进
`Chan.Defs.Dynamics.DivGeometry.progresses h w.later side = true` 时，
参照集取闭跨度 `[w.earlier.first, w.later.first]` 与截到 `w.later.first - 1` 的结果相等。 -/
theorem c2_boundary_irrelevant_of_progresses (h : List ℚ) (side : Dir) (w : ForceWindow)
    (hstrict : w.earlier.first < w.later.first)
    (hprog : progresses h w.later side = true) :
    MakesNewExtreme h side ⟨w.earlier.first, w.later.first, le_trans w.earlier.ordered w.ordered⟩ w.later =
    MakesNewExtreme h side ⟨w.earlier.first, w.later.first - 1, by omega⟩ w.later := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h1
    exact makesNewExtreme_mono_ref h side ⟨w.earlier.first, w.later.first - 1, by omega⟩
      ⟨w.earlier.first, w.later.first, le_trans w.earlier.ordered w.ordered⟩ w.later
      ⟨le_refl _, Nat.sub_le _ _⟩ h1
  · intro h2
    rw [makesNewExtreme_iff_forall] at h2 ⊢
    obtain ⟨h1l, hcl, y, hy, hall⟩ := h2
    have hlf : w.later.first < h.length := lt_of_le_of_lt w.later.ordered hcl
    refine ⟨hlf, hcl, ?_⟩
    obtain ⟨clo, chi, hcb⟩ := bounds?_some_of_lt h w.later hcl
    obtain ⟨_, hcmin, hcmax⟩ := (bounds?_eq_some_iff h w.later clo chi).mp hcb
    unfold progresses at hprog
    cases hf : h[w.later.first]? with
    | none => simp [hf] at hprog
    | some pf =>
      cases hl : h[w.later.last]? with
      | none => simp [hf, hl] at hprog
      | some pl =>
        simp only [hf, hl] at hprog
        have hpl_mem : pl ∈ samples h w.later :=
          (mem_samples_iff h w.later hcl pl).mpr ⟨w.later.last, w.later.ordered, le_refl _, hl⟩
        cases side with
        | up =>
          simp only [ahead, decide_eq_true_eq] at hprog hall ⊢
          refine ⟨chi, (list_max?_props hcmax).1, fun x hx => ?_⟩
          rw [mem_samples_iff h _ hlf] at hx
          obtain ⟨k, hk1, hk2, hget⟩ := hx
          by_cases hkeq : k = w.later.first
          · subst hkeq
            rw [hf] at hget
            obtain rfl := Option.some.inj hget
            exact lt_of_lt_of_le hprog ((list_max?_props hcmax).2 pl hpl_mem)
          · have hk1' : w.earlier.first ≤ k := hk1
            have hk2' : k ≤ w.later.first := hk2
            have hx2 : x ∈ samples h ⟨w.earlier.first, w.later.first - 1, by omega⟩ :=
              (mem_samples_iff h _ h1l x).mpr ⟨k, hk1', by change k ≤ w.later.first - 1; omega, hget⟩
            exact lt_of_lt_of_le (hall x hx2) ((list_max?_props hcmax).2 y hy)
        | down =>
          simp only [ahead, decide_eq_true_eq] at hprog hall ⊢
          refine ⟨clo, (list_min?_props hcmin).1, fun x hx => ?_⟩
          rw [mem_samples_iff h _ hlf] at hx
          obtain ⟨k, hk1, hk2, hget⟩ := hx
          by_cases hkeq : k = w.later.first
          · subst hkeq
            rw [hf] at hget
            obtain rfl := Option.some.inj hget
            exact lt_of_le_of_lt ((list_min?_props hcmin).2 pl hpl_mem) hprog
          · have hk1' : w.earlier.first ≤ k := hk1
            have hk2' : k ≤ w.later.first := hk2
            have hx2 : x ∈ samples h ⟨w.earlier.first, w.later.first - 1, by omega⟩ :=
              (mem_samples_iff h _ h1l x).mpr ⟨k, hk1', by change k ≤ w.later.first - 1; omega, hget⟩
            exact lt_of_le_of_lt ((list_min?_props hcmin).2 y hy) (hall x hx2)

/-- 充分一致域：当锚覆盖 `cov` 落在 `[w.earlier.first, w.later.first]` 之内，且 `w.earlier` 与 `cov`
逐点填满该闭跨度时，C2 与 C3 相等。 -/
theorem c2_eq_c3_of_cover_fills (trendStart : Nat) (h : List ℚ) (side : Dir) (w : ForceWindow)
    (cov : Span) (core : Bar ℚ) (hanc : w.anchor = some (cov, core))
    (hsub : w.earlier.first ≤ cov.first ∧ cov.last ≤ w.later.first)
    (hfill : ∀ k, w.earlier.first ≤ k → k ≤ w.later.first →
      (w.earlier.first ≤ k ∧ k ≤ w.earlier.last) ∨ (cov.first ≤ k ∧ k ≤ cov.last)) :
    makesNewExtremeWith .betweenSegments trendStart h side w =
    makesNewExtremeWith .earlierAndCover trendStart h side w := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact c2_imp_c3_of_cover_within trendStart h side w
      (fun c' _ h' => by rw [hanc] at h'; cases h'; exact hsub)
  · intro h3
    simp only [makesNewExtremeWith, hanc, Bool.and_eq_true] at h3 ⊢
    obtain ⟨he, hc⟩ := h3
    rw [makesNewExtreme_iff_forall] at he hc ⊢
    obtain ⟨hel, hll, y1, hy1, hall1⟩ := he
    obtain ⟨hcl, _, y2, hy2, hall2⟩ := hc
    have hlf : w.later.first < h.length := lt_of_le_of_lt w.later.ordered hll
    obtain ⟨clo, chi, hcb⟩ := bounds?_some_of_lt h w.later hll
    obtain ⟨_, hcmin, hcmax⟩ := (bounds?_eq_some_iff h w.later clo chi).mp hcb
    refine ⟨hlf, hll, ?_⟩
    cases side with
    | up =>
      simp only [ahead, decide_eq_true_eq] at hall1 hall2 ⊢
      refine ⟨chi, (list_max?_props hcmax).1, fun x hx => ?_⟩
      rw [mem_samples_iff h _ hlf] at hx
      obtain ⟨k, hk1, hk2, hget⟩ := hx
      rcases hfill k hk1 hk2 with ⟨ha1, ha2⟩ | ⟨hb1, hb2⟩
      · have hxe : x ∈ samples h w.earlier := (mem_samples_iff h w.earlier hel x).mpr ⟨k, ha1, ha2, hget⟩
        exact lt_of_lt_of_le (hall1 x hxe) ((list_max?_props hcmax).2 y1 hy1)
      · have hxc : x ∈ samples h cov := (mem_samples_iff h cov hcl x).mpr ⟨k, hb1, hb2, hget⟩
        exact lt_of_lt_of_le (hall2 x hxc) ((list_max?_props hcmax).2 y2 hy2)
    | down =>
      simp only [ahead, decide_eq_true_eq] at hall1 hall2 ⊢
      refine ⟨clo, (list_min?_props hcmin).1, fun x hx => ?_⟩
      rw [mem_samples_iff h _ hlf] at hx
      obtain ⟨k, hk1, hk2, hget⟩ := hx
      rcases hfill k hk1 hk2 with ⟨ha1, ha2⟩ | ⟨hb1, hb2⟩
      · have hxe : x ∈ samples h w.earlier := (mem_samples_iff h w.earlier hel x).mpr ⟨k, ha1, ha2, hget⟩
        exact lt_of_le_of_lt ((list_min?_props hcmin).2 y1 hy1) (hall1 x hxe)
      · have hxc : x ∈ samples h cov := (mem_samples_iff h cov hcl x).mpr ⟨k, hb1, hb2, hget⟩
        exact lt_of_le_of_lt ((list_min?_props hcmin).2 y2 hy2) (hall2 x hxc)

/-- 四档充分一致域：当锚覆盖（若有）落在 `[min trendStart w.earlier.first, w.later.first]` 之内，
且该闭跨度内每个观测样本都由 `w.earlier` 中某个样本沿比较方向支配时，四种读法两两相等。 -/
theorem all_four_agree_of_earlier_dominates (trendStart : Nat) (h : List ℚ) (side : Dir)
    (w : ForceWindow)
    (hcov_in : ∀ cov core, w.anchor = some (cov, core) →
      min trendStart w.earlier.first ≤ cov.first ∧ cov.last ≤ w.later.first)
    (hdom : ∀ k, min trendStart w.earlier.first ≤ k → k ≤ w.later.first →
      ∀ x, h[k]? = some x → ∃ m ∈ samples h w.earlier, ¬ ahead side x m) :
    makesNewExtremeWith .earlierOnly trendStart h side w =
      makesNewExtremeWith .betweenSegments trendStart h side w ∧
    makesNewExtremeWith .betweenSegments trendStart h side w =
      makesNewExtremeWith .earlierAndCover trendStart h side w ∧
    makesNewExtremeWith .earlierAndCover trendStart h side w =
      makesNewExtremeWith .sinceTrendStart trendStart h side w := by
  have h14 : makesNewExtremeWith .earlierOnly trendStart h side w =
      makesNewExtremeWith .sinceTrendStart trendStart h side w := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h1
      rw [makesNewExtremeWith, makesNewExtreme_iff_forall] at h1
      rw [makesNewExtremeWith, makesNewExtreme_iff_forall]
      obtain ⟨hel, hll, y, hy, hall⟩ := h1
      have hlf : w.later.first < h.length := lt_of_le_of_lt w.later.ordered hll
      refine ⟨hlf, hll, y, hy, fun x hx => ?_⟩
      rw [mem_samples_iff h _ hlf] at hx
      obtain ⟨k, hk1, hk2, hget⟩ := hx
      obtain ⟨m, hm, hnot⟩ := hdom k hk1 hk2 x hget
      have hym := hall m hm
      cases side with
      | up =>
        simp only [ahead, decide_eq_true_eq, not_lt] at hnot hym ⊢
        exact lt_of_le_of_lt hnot hym
      | down =>
        simp only [ahead, decide_eq_true_eq, not_lt] at hnot hym ⊢
        exact lt_of_lt_of_le hym hnot
    · intro h4
      exact c2_imp_c1 trendStart h side w (c4_imp_c2 trendStart h side w h4)
  have h12 : makesNewExtremeWith .earlierOnly trendStart h side w =
      makesNewExtremeWith .betweenSegments trendStart h side w := by
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h1 => c4_imp_c2 trendStart h side w (h14 ▸ h1), c2_imp_c1 trendStart h side w⟩
  have h13 : makesNewExtremeWith .earlierOnly trendStart h side w =
      makesNewExtremeWith .earlierAndCover trendStart h side w := by
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h1 => c4_imp_c3_of_cover_within trendStart h side w hcov_in (h14 ▸ h1),
      c3_imp_c1 trendStart h side w⟩
  exact ⟨h12, h12.symm.trans h13, h13.symm.trans h14⟩

/-! ### 结构性质：镜像等变、前缀因果与右延拓稳定 -/

private theorem samples_map_neg (h : List ℚ) (w : Span) :
    samples (h.map Neg.neg) w = (samples h w).map Neg.neg := by
  simp [samples, List.extract_eq_take_drop, List.map_take, List.map_drop]

private theorem makesNewExtreme_mirror (h : List ℚ) (side : Dir) (a c : Span) :
    MakesNewExtreme (h.map Neg.neg) side.flip a c = MakesNewExtreme h side a c := by
  apply Bool.eq_iff_iff.mpr
  rw [makesNewExtreme_iff_forall, makesNewExtreme_iff_forall]
  simp only [List.length_map, samples_map_neg, List.mem_map]
  constructor
  · rintro ⟨ha, hc, _, ⟨y, hy, rfl⟩, hall⟩
    refine ⟨ha, hc, y, hy, fun x hx => ?_⟩
    have hneg := hall (-x) ⟨x, hx, rfl⟩
    cases side <;> simp [ahead, Dir.flip] at hneg ⊢ <;> linarith
  · rintro ⟨ha, hc, y, hy, hall⟩
    refine ⟨ha, hc, -y, ⟨y, hy, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hpos := hall x hx
    cases side <;> simp [ahead, Dir.flip] at hpos ⊢ <;> linarith

/-- 镜像等变性：四种参照集候选读法在价格取负与方向翻转下保持不变。 -/
theorem makesNewExtremeWith_mirror (kind : ExtremeRefKind) (trendStart : Nat)
    (h : List ℚ) (side : Dir) (w : ForceWindow) :
    makesNewExtremeWith kind trendStart (h.map Neg.neg) side.flip w =
    makesNewExtremeWith kind trendStart h side w := by
  cases kind with
  | earlierOnly => exact makesNewExtreme_mirror h side w.earlier w.later
  | betweenSegments => exact makesNewExtreme_mirror h side _ w.later
  | sinceTrendStart => exact makesNewExtreme_mirror h side _ w.later
  | earlierAndCover =>
    unfold makesNewExtremeWith
    rw [makesNewExtreme_mirror]
    cases w.anchor with
    | none => rfl
    | some pair => simp only [makesNewExtreme_mirror]

private theorem samples_take_eq (h : List ℚ) (w : Span) (n : Nat) (hwn : w.last + 1 ≤ n) :
    samples (h.take n) w = samples h w := by
  simp only [samples, List.extract_eq_take_drop]
  rw [List.drop_take, List.take_take]
  have hmin : min (w.last + 1 - w.first) (n - w.first) = w.last + 1 - w.first := by omega
  rw [hmin]

private theorem makesNewExtreme_prefix_eq (h₁ h₂ : List ℚ) (side : Dir) (a c : Span) (n : Nat)
    (ha : a.last + 1 ≤ n) (hc : c.last + 1 ≤ n)
    (hpre : h₁.take n = h₂.take n) :
    MakesNewExtreme h₁ side a c = MakesNewExtreme h₂ side a c := by
  have hlen_iff : ∀ k, k < n → (k < h₁.length ↔ k < h₂.length) := by
    intro k hk
    have hlen : (h₁.take n).length = (h₂.take n).length := congrArg List.length hpre
    simp only [List.length_take] at hlen
    omega
  have hsamp : ∀ w : Span, w.last + 1 ≤ n → samples h₁ w = samples h₂ w := by
    intro w hwn
    rw [← samples_take_eq h₁ w n hwn, ← samples_take_eq h₂ w n hwn, hpre]
  have hbd : ∀ w : Span, w.last + 1 ≤ n → bounds? h₁ w = bounds? h₂ w := by
    intro w hwn
    unfold bounds?
    have hlt : w.last < h₁.length ↔ w.last < h₂.length := hlen_iff w.last (by omega)
    by_cases h1 : w.last ≥ h₁.length
    · have h2 : w.last ≥ h₂.length := by omega
      simp [h1, h2]
    · have h2 : ¬ w.last ≥ h₂.length := by omega
      simp [h1, h2, hsamp w hwn]
  unfold MakesNewExtreme
  rw [hbd a ha, hbd c hc]

/-- 前缀因果性：C1、C2、C4 无附加覆盖条件即只依赖 `h.take (w.later.last + 1)`；
C3 在中枢覆盖右端不越过 `w.later.last` 的充分条件下同样只依赖该前缀
（无该条件时，抽象窗口上存在反例，见 `ChanTest.Fm2556ExtremeRefWitnesses.wit_c3_noncausal_future_cover`）。 -/
theorem makesNewExtremeWith_causal (kind : ExtremeRefKind) (trendStart : Nat)
    (h₁ h₂ : List ℚ) (side : Dir) (w : ForceWindow)
    (hcov : kind = .earlierAndCover → ∀ cov core, w.anchor = some (cov, core) → cov.last ≤ w.later.last)
    (hpre : h₁.take (w.later.last + 1) = h₂.take (w.later.last + 1)) :
    makesNewExtremeWith kind trendStart h₁ side w =
    makesNewExtremeWith kind trendStart h₂ side w := by
  have he : w.earlier.last + 1 ≤ w.later.last + 1 :=
    Nat.succ_le_succ (le_trans w.ordered w.later.ordered)
  have hf : w.later.first + 1 ≤ w.later.last + 1 := Nat.succ_le_succ w.later.ordered
  cases kind with
  | earlierOnly => exact makesNewExtreme_prefix_eq h₁ h₂ side w.earlier w.later _ he (le_refl _) hpre
  | betweenSegments => exact makesNewExtreme_prefix_eq h₁ h₂ side _ w.later _ hf (le_refl _) hpre
  | sinceTrendStart => exact makesNewExtreme_prefix_eq h₁ h₂ side _ w.later _ hf (le_refl _) hpre
  | earlierAndCover =>
    simp only [makesNewExtremeWith]
    rw [makesNewExtreme_prefix_eq h₁ h₂ side w.earlier w.later _ he (le_refl _) hpre]
    cases hanc : w.anchor with
    | none => simp
    | some pair =>
      obtain ⟨cov, core⟩ := pair
      have hcl : cov.last + 1 ≤ w.later.last + 1 := Nat.succ_le_succ (hcov rfl cov core hanc)
      simp only [makesNewExtreme_prefix_eq h₁ h₂ side cov w.later _ hcl (le_refl _) hpre]

/-- 右延拓稳定性：当后段完整可见（`w.later.last < h.length`）且 C3 满足覆盖上界
`cov.last ≤ w.later.last` 时，在 `h` 右端追加任意 `tail` 不改变判定结果。 -/
theorem makesNewExtremeWith_append_stable (kind : ExtremeRefKind) (trendStart : Nat)
    (h tail : List ℚ) (side : Dir) (w : ForceWindow)
    (hl : w.later.last < h.length)
    (hcov : kind = .earlierAndCover → ∀ cov core, w.anchor = some (cov, core) → cov.last ≤ w.later.last) :
    makesNewExtremeWith kind trendStart (h ++ tail) side w =
    makesNewExtremeWith kind trendStart h side w := by
  apply makesNewExtremeWith_causal kind trendStart (h ++ tail) h side w hcov
  rw [List.take_append_of_le_length hl]

/-! ### 创新极值与出核的正向条件定理 -/

/-- #2556 研究的窗口极值出核辅助谓词，未落地为主干定义。
判别跨度 `c` 的方向极值是否严格越过中枢 `z` 的核沿；与主干收束端价出核谓词
`Chan.Defs.Signal.firstExit` 的条件桥接见
`Chan.Proofs.DivergenceLimitsExtremeRef.window_exit_implies_firstExit_of_extreme_at_end`。 -/
def windowExtremeExitsCore (h : List ℚ) (z : Center ℚ) (side : Dir) (c : Span) : Bool :=
  match bounds? h c with
  | some y => ahead side (extremum side y) (edge side z.core)
  | none => false

/-- 带前提的正向出核引理：若首成核段 `z.a` 的包络与 `h` 观测一致，且 `z.a.source` 含于参照跨度 `ref`，
则 `Chan.Defs.Dynamics.MakesNewExtreme h side ref c = true` 蕴含窗口极值出核
`Chan.Proofs.DivergenceLimitsExtremeRef.windowExtremeExitsCore h z side c = true`。 -/
theorem makesNewExtreme_implies_window_exit_of_seed_within
    (h : List ℚ) (z : Center ℚ) (side : Dir) (ref c : Span)
    (hobs : bounds? h z.a.source = some (z.a.range.lo, z.a.range.hi))
    (hsub : SpanWithin z.a.source ref)
    (hnew : MakesNewExtreme h side ref c = true) :
    windowExtremeExitsCore h z side c = true := by
  have ha_new : MakesNewExtreme h side z.a.source c = true :=
    makesNewExtreme_mono_ref h side z.a.source ref c hsub hnew
  unfold MakesNewExtreme at ha_new
  rw [hobs] at ha_new
  unfold windowExtremeExitsCore
  cases hc : bounds? h c with
  | none => simp [hc] at ha_new
  | some y =>
    simp only [hc] at ha_new ⊢
    cases side with
    | up =>
      simp only [ahead, extremum, edge] at ha_new ⊢
      have hcore_le : z.core.hi ≤ z.a.range.hi := by
        simp only [Center.core, Center.seedBounds]
        exact le_trans (min_le_left _ _) (min_le_left _ _)
      exact decide_eq_true (lt_of_le_of_lt hcore_le (of_decide_eq_true ha_new))
    | down =>
      simp only [ahead, extremum, edge] at ha_new ⊢
      have hcore_ge : z.a.range.lo ≤ z.core.lo := by
        simp only [Center.core, Center.seedBounds]
        exact le_trans (le_max_left _ _) (le_max_left _ _)
      exact decide_eq_true (lt_of_lt_of_le (of_decide_eq_true ha_new) hcore_ge)

/-- C3 正向出核定理：当 `w.anchor = some (cov, z.core)`、首成核段 `z.a` 的包络与 `h` 观测一致，
且 `z.a.source` 含于 `cov` 时，C3 蕴含窗口极值出核。 -/
theorem c3_implies_window_exit (trendStart : Nat) (h : List ℚ) (z : Center ℚ) (side : Dir)
    (w : ForceWindow) (cov : Span)
    (hanc : w.anchor = some (cov, z.core))
    (hobs : bounds? h z.a.source = some (z.a.range.lo, z.a.range.hi))
    (hsub : SpanWithin z.a.source cov)
    (h3 : makesNewExtremeWith .earlierAndCover trendStart h side w = true) :
    windowExtremeExitsCore h z side w.later = true := by
  simp only [makesNewExtremeWith, hanc, Bool.and_eq_true] at h3
  exact makesNewExtreme_implies_window_exit_of_seed_within h z side cov w.later hobs hsub h3.2

/-- C2 正向出核定理：当首成核段 `z.a` 的包络与 `h` 观测一致且 `z.a.source` 含于
`[w.earlier.first, w.later.first]` 时，C2 蕴含窗口极值出核（C4 可经 `c4_imp_c2` 推得）。 -/
theorem c2_implies_window_exit (trendStart : Nat) (h : List ℚ) (z : Center ℚ) (side : Dir)
    (w : ForceWindow)
    (hobs : bounds? h z.a.source = some (z.a.range.lo, z.a.range.hi))
    (hsub : SpanWithin z.a.source ⟨w.earlier.first, w.later.first, le_trans w.earlier.ordered w.ordered⟩)
    (h2 : makesNewExtremeWith .betweenSegments trendStart h side w = true) :
    windowExtremeExitsCore h z side w.later = true :=
  makesNewExtreme_implies_window_exit_of_seed_within h z side _ w.later hobs hsub h2

/-- C1 正向出核定理：当 `w.earlier` 中存在至少一个样本达到或越过 `edge side z.core` 时，
C1 蕴含窗口极值出核。 -/
theorem c1_implies_window_exit_of_earlier_reaches_edge
    (h : List ℚ) (z : Center ℚ) (side : Dir) (w : ForceWindow)
    (hreach : ∃ x ∈ samples h w.earlier, ¬ ahead side (edge side z.core) x)
    (h1 : MakesNewExtreme h side w.earlier w.later = true) :
    windowExtremeExitsCore h z side w.later = true := by
  rw [makesNewExtreme_iff_forall] at h1
  obtain ⟨_, hcl, y, hy, hall⟩ := h1
  obtain ⟨clo, chi, hc⟩ := bounds?_some_of_lt h w.later hcl
  obtain ⟨_, hcmin, hcmax⟩ := (bounds?_eq_some_iff h w.later clo chi).mp hc
  obtain ⟨x, hx, hnot⟩ := hreach
  have hyx := hall x hx
  unfold windowExtremeExitsCore
  rw [hc]
  cases side with
  | up =>
    simp only [ahead, extremum, edge, decide_eq_true_eq] at hnot hyx ⊢
    have hge : z.core.hi ≤ x := le_of_not_gt hnot
    exact lt_of_le_of_lt hge (lt_of_lt_of_le hyx ((list_max?_props hcmax).2 y hy))
  | down =>
    simp only [ahead, extremum, edge, decide_eq_true_eq] at hnot hyx ⊢
    have hle : x ≤ z.core.lo := le_of_not_gt hnot
    exact lt_of_le_of_lt ((list_min?_props hcmin).2 y hy) (lt_of_lt_of_le hyx hle)

/-- 窗口极值出核推至收束端价出核的充分条件：当离开段 `c` 的方向极值恰在收束端价 `lastPrice` 处取到时，
`Chan.Proofs.DivergenceLimitsExtremeRef.windowExtremeExitsCore` 蕴含 `Chan.Defs.Signal.firstExit`。 -/
theorem window_exit_implies_firstExit_of_extreme_at_end
    (h : List ℚ) (z : Center ℚ) (side : Dir) (c : Span) (lastPrice : ℚ)
    (_hlast : h[c.last]? = some lastPrice)
    (hext : ∀ lo hi, bounds? h c = some (lo, hi) → extremum side (lo, hi) = lastPrice)
    (hwin : windowExtremeExitsCore h z side c = true) :
    firstExit z side lastPrice = true := by
  unfold windowExtremeExitsCore at hwin
  cases hc : bounds? h c with
  | none => simp [hc] at hwin
  | some pair =>
    simp only [hc] at hwin
    have heq := hext pair.1 pair.2 hc
    unfold firstExit
    rw [← heq]
    exact hwin

end Chan.Proofs.DivergenceLimitsExtremeRef
