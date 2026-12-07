module

public import Chan.Proxy.Ema
public import Chan.Proxy.MaArea
public import Chan.Defs.Dynamics.Divergence
public import Chan.Defs.Limits.Liveness
public import Chan.Proofs.RealEndpoints
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 背驰、均线面积与弱安全收口引理（#2322 收口，Refs #2557）

本模块收纳票 #2322 独审在 `Lemmas.lean`、`Scope.lean` 与 `inventory/CloseoutWitnesses.lean`
中证出的一般性定理：

1. 均线面积与 EMA 端点差（`maAvgForce_eq_abs_signed_of_sameSide`、`maSignedArea_eq_endpointDiff`）：
   其中 `maSignedArea_eq_endpointDiff` 显式要求 `1 ≤ s` 与 `s ≤ e`（倒窗反例另见
   `ChanTest.Closeout2322Regressions.reversed_interval_endpoint_counterexample`）。
2. 背驰确认与区间套（`divTouchedCore_imp_crossedCore`、`nestedDivChain_of_strict`、
   `nestedDivChain_erase`）。
3. 弱安全与第三段几何卖点（`weakSafety_imp_unbounded`、`weakSafety_exit_in_third_leg`、
   `third_leg_of_observed`）：前两条已推广至任意线性序类型 `{P : Type u} [LinearOrder P]`，
   后一条使用 `Chan.Proofs.RealEndpoints.bounds_eq_some_iff` 故保留价格类型 `ℚ`。
4. 末枢作用域单元素与内部反转支入枢窗为空（`last_scope_is_singleton`、`second_branch_entry_always_none`）：
   #2556 已裁定：内部反转支登记未决，保持现行，现行写法仅经再离窗返回；此处仅陈述现行定义下的性质。
-/

@[expose] public section

namespace Chan.Proofs.DivergenceCloseout

open Chan.Proxy Chan.Defs Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Level
open Chan.Defs.Order Chan.Defs.Center Chan.Defs.Dynamics Chan.Defs.Limits
open Chan.Defs.Dynamics.DivGeometry

universe u

/-- 来源票 #2322（裁定 §1.3，独审原名 `Audit2322.Lemmas.maAvgForce_eq_abs_signed_of_sameSide`）。
均线读数 `maAvgForce` 与 `maSignedAvgForce` 的主干接口固定在 `ℕ → ℚ` 上，故价格类型保持 `ℚ`。
在 `s ≤ e` 且闭窗 `[s, e]` 上均线差保持同侧（`MaSameSide f g s e`）时，无向均线力度等于带号均线力度的绝对值。 -/
theorem maAvgForce_eq_abs_signed_of_sameSide (f g : ℕ → ℚ) (s e : ℕ) (h : s ≤ e)
    (hs : MaSameSide f g s e) : maAvgForce f g s e h = |maSignedAvgForce f g s e h| := by
  let n := e + 1 - s
  have calcPos (a b : ℕ → ℚ) (H : ∀ i : Fin n, 0 ≤ a (s + i.val) - b (s + i.val)) :
      maPosArea a b s e = maSignedArea a b s e ∧ maPosArea b a s e = 0 ∧ 0 ≤ maSignedArea a b s e := by
    unfold maPosArea maSignedArea
    change (∑ i ∈ Finset.range n, _) = _ ∧ _ = _ ∧ _
    constructor
    · apply Finset.sum_congr rfl
      intro i hi
      exact max_eq_left (H ⟨i, Finset.mem_range.mp hi⟩)
    constructor
    · apply Finset.sum_eq_zero
      intro i hi
      have := H ⟨i, Finset.mem_range.mp hi⟩
      apply max_eq_right
      linarith
    · apply Finset.sum_nonneg
      intro i hi
      exact H ⟨i, Finset.mem_range.mp hi⟩
  rcases hs with hs | hs
  · obtain ⟨a, b, c⟩ := calcPos f g hs
    simp [maAvgForce, maSignedAvgForce, maNegArea, a, b, abs_of_nonneg (div_nonneg c (Nat.cast_nonneg _))]
  · have hx : ∀ i : Fin n, 0 ≤ g (s + i.val) - f (s + i.val) := fun i => by linarith [hs i]
    obtain ⟨a, b, c⟩ := calcPos g f hx
    have eq : maSignedArea f g s e = -maSignedArea g f s e := by
      unfold maSignedArea
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro _ _
      ring
    simp [maAvgForce, maSignedAvgForce, maNegArea, a, b, eq, neg_div,
      abs_of_nonneg (div_nonneg c (Nat.cast_nonneg _))]

/-- 来源票 #2322（裁定 §1.2(4)，独审原名 `Audit2322.Lemmas.maSignedArea_eq_endpointDiff`）。
`emaSeq` 与 `maSignedArea` 的主干接口固定在 `ℚ` 上，故价格类型保持 `ℚ`。
对同一价格序列 `x` 上的两条 EMA，令 `ψ t = (1 - q.alpha) / q.alpha * g t - (1 - p.alpha) / p.alpha * f t`。
在 `1 ≤ s` 且 `s ≤ e` 下，有 `maSignedArea f g s e = ψ e - ψ (s - 1)`。
去掉 `s ≤ e` 时对倒窗不成立，反例见 `ChanTest.Closeout2322Regressions.reversed_interval_endpoint_counterexample`。 -/
theorem maSignedArea_eq_endpointDiff (p q : EmaParams) (x : ℕ → ℚ) (s e : ℕ)
    (hs : 1 ≤ s) (he : s ≤ e) :
    let f := emaSeq p x
    let g := emaSeq q x
    let ψ := fun t => (1 - q.alpha) / q.alpha * g t - (1 - p.alpha) / p.alpha * f t
    maSignedArea f g s e = ψ e - ψ (s - 1) := by
  dsimp only
  let ψ := fun t => (1 - q.alpha) / q.alpha * emaSeq q x t - (1 - p.alpha) / p.alpha * emaSeq p x t
  have step (k : ℕ) : emaSeq p x (k + 1) - emaSeq q x (k + 1) = ψ (k + 1) - ψ k := by
    dsimp [ψ, emaSeq]
    field_simp [ne_of_gt p.alpha_pos, ne_of_gt q.alpha_pos]
    ring
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have tel (n : ℕ) :
      (∑ i ∈ Finset.range n, (emaSeq p x (b + 1 + i) - emaSeq q x (b + 1 + i))) = ψ (b + n) - ψ b := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, show b + 1 + n = b + n + 1 by omega, step]
      change ψ (b + n) - ψ b + (ψ (b + n + 1) - ψ (b + n)) = ψ (b + n + 1) - ψ b
      abel
  unfold maSignedArea
  rw [tel, show b + (e + 1 - (b + 1)) = e by omega]
  rfl

/-- 来源票 #2322（裁定 §3.1，独审原名 `Audit2322.Lemmas.divTouchedCore_imp_crossedCore`）。
`DivAnalysis` 主干接口固定在 `ℚ` 上，故价格类型保持 `ℚ`。
同一规则、分析器、层深、历史、延拓、方向、比较规格与比较档下，落核确认（`DivTouchedCore`）推出越沿确认（`DivCrossedCore`）。
本定理为单向蕴含，反向不成立（跳穿反例见 `ChanTest.Closeout2322Regressions.w15`）。 -/
theorem divTouchedCore_imp_crossedCore (r : BlockRule.{0}) (a : DivAnalysis r) (k n : Nat)
    (h t : List ℚ) (d : Dir) (s : ForceSpec) (m : ForceCompareMode) :
    DivTouchedCore r a k n h t d s m = true → DivCrossedCore r a k n h t d s m = true := by
  unfold DivTouchedCore DivCrossedCore confirmedBy
  cases hf : a k h <;> cases hb : bounds? h s.window.later <;>
    simp only [Bool.and_false, Bool.false_eq_true, imp_self, Bool.and_eq_true]
  rintro ⟨online, ht, cap⟩
  refine ⟨online, ?_, cap⟩
  simp only [Option.any_eq_true_iff_get, List.any_eq_true] at ht ⊢
  obtain ⟨hs, p, hp, hin⟩ := ht
  refine ⟨hs, p, hp, ?_⟩
  simp only [touches, decide_eq_true_eq] at hin
  cases d <;> simp only [ahead, edge, Bool.not_eq_true'] <;> apply decide_eq_false <;>
    first | exact not_lt_of_ge hin.2 | exact not_lt_of_ge hin.1

/-- 来源票 #2322（裁定 §4.4，独审原名 `Audit2322.Lemmas.nestedDivChain_of_strict`）。
`DivAnalysis` 主干接口固定在 `ℚ` 上，故价格类型保持 `ℚ`。
严格区间套链（`StrictNestedDivChain`）成立推出同一条链上的主干区间套链（`NestedDivChain`）成立。 -/
theorem nestedDivChain_of_strict (r : BlockRule.{0}) (a : DivAnalysis r) (n : Nat) (h : List ℚ)
    (d : Dir) (s : ForceSpec) (m : ForceCompareMode) (c : List (Nat × Span)) :
    StrictNestedDivChain r a n h d s m c = true → NestedDivChain r a n h d s m c = true := by
  simp only [StrictNestedDivChain, NestedDivChain, Bool.and_eq_true, List.all_eq_true]
  rintro ⟨ok, hh⟩
  refine ⟨ok, ?_⟩
  rintro ⟨⟨k, u⟩, j, v⟩ hp
  obtain ⟨hk, hu, _⟩ := of_decide_eq_true (hh _ hp)
  exact decide_eq_true ⟨by omega, hu⟩

private abbrev ChainStep (x y : Nat × Span) := y.1 < x.1 ∧ SpanWithin y.2 x.2

private theorem chainStep_trans {a b c : Nat × Span} (h : ChainStep a b) (g : ChainStep b c) :
    ChainStep a c :=
  ⟨lt_trans g.1 h.1, le_trans h.2.1 g.2.1, le_trans g.2.2 h.2.2⟩

private theorem adjacent_iff_pairwise (xs : List (Nat × Span)) :
    ((xs.zip xs.tail).all fun (x, y) => decide (ChainStep x y)) = true ↔ xs.Pairwise ChainStep := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
        decide_eq_true_eq] at ih ⊢
      rw [ih]
      conv_rhs => rw [List.pairwise_cons]
      constructor
      · rintro ⟨xy, h⟩
        refine ⟨?_, h⟩
        intro v hv
        rcases List.mem_cons.mp hv with e | ht
        · simpa [e] using xy
        · exact chainStep_trans xy ((List.pairwise_cons.mp h).1 _ ht)
      · exact fun h => ⟨h.1 _ List.mem_cons_self, h.2⟩

/-- 来源票 #2322（裁定 §4.4，独审原名 `Audit2322.Lemmas.nestedDivChain_erase`）。
`DivAnalysis` 主干接口固定在 `ℚ` 上，故价格类型保持 `ℚ`。
若 `NestedDivChain` 在 `x :: ys` 上成立且 `zs` 是 `ys` 的子列，则保留首项 `x` 后的 `x :: zs` 仍满足 `NestedDivChain`。 -/
theorem nestedDivChain_erase (r : BlockRule.{0}) (a : DivAnalysis r) (n : Nat) (h : List ℚ)
    (d : Dir) (s : ForceSpec) (m : ForceCompareMode) (x : Nat × Span) (ys zs : List (Nat × Span))
    (sub : zs.Sublist ys) :
    NestedDivChain r a n h d s m (x :: ys) = true →
      NestedDivChain r a n h d s m (x :: zs) = true := by
  simp only [NestedDivChain, checkedChain, List.head?_cons, List.tail_cons, Option.any_some,
    Bool.and_eq_true, List.all_eq_true]
  rintro ⟨⟨ht, ho⟩, ha⟩
  refine ⟨⟨ht, fun v hv => ho v (sub.subset hv)⟩, ?_⟩
  have hp := (adjacent_iff_pairwise (x :: ys)).mp (List.all_eq_true.mpr ha)
  exact List.all_eq_true.mp ((adjacent_iff_pairwise (x :: zs)).mpr (hp.sublist (sub.cons_cons x)))

/-- 来源票 #2322（裁定 §5.4，独审原名 `Audit2322.Lemmas.weakSafety_imp_unbounded`，
已由 `Type` 推广至 `{P : Type u} [LinearOrder P]`）。
在同一块规则 `r`、读层器 `rs` 与买点谓词 `b` 下，有期限弱安全规格（`WeakSafetySpec`）推出
无期限弱安全规格（`UnboundedWeakSafetySpec`）。 -/
theorem weakSafety_imp_unbounded {P : Type u} [LinearOrder P]
    (r : BlockRule.{u}) (rs : StageReader P r) (b : Decomposition P → Prop) :
    WeakSafetySpec r rs b → UnboundedWeakSafetySpec r rs b := by
  rintro safe x depth buy t hbt hb ⟨z, hz, hbm, hmt⟩
  obtain ⟨i, hi, _, hp⟩ := safe x depth buy t hbt hb z hz _ rfl hbm hmt
  exact ⟨i, hi, hp⟩

/-- 来源票 #2322（裁定 §5.3，独审原名 `Audit2322.Lemmas.weakSafety_exit_in_third_leg`，
已由 `ℚ` 推广至 `{P : Type u} [LinearOrder P]`）。
第三段几何卖点引理：在显式前提 `x buy = z.a.range.lo`（买价等于中枢第一段低点）、
`buy < z.c.source.first`（买入时刻早于第三段起点）以及 `realized`（第三段来源跨度内存在某时刻 `t`
实际取到第三段高点 `z.c.range.hi`）同时成立时，存在 `t` 位于第三段跨度内满足 `buy < t` 且 `x buy ≤ x t`。
本定理不自动把任意 `StageReader` 视为真实观测，也不证明交易系统能够选出买入后第一个同级中枢。 -/
theorem weakSafety_exit_in_third_leg {P : Type u} [LinearOrder P]
    (x : ℕ → P) (z : Center P) (buy : Nat)
    (b : x buy = z.a.range.lo) (before : buy < z.c.source.first)
    (realized : ∃ t, z.c.source.first ≤ t ∧ t ≤ z.c.source.last ∧ x t = z.c.range.hi) :
    ∃ t, buy < t ∧ z.c.source.first ≤ t ∧ t ≤ z.c.source.last ∧ x buy ≤ x t := by
  obtain ⟨t, hs, he, hp⟩ := realized
  refine ⟨t, lt_of_lt_of_le before hs, hs, he, ?_⟩
  rw [b, hp]
  have H := z.seed
  change max (max _ _) _ ≤ min (min _ _) _ at H
  exact (le_max_left ..).trans ((le_max_left ..).trans (H.trans (min_le_right ..)))

/-- 来源票 #2322（裁定 §5.3，独审原名 `Audit2322.Lemmas.third_leg_of_observed`）。
`Chan.Proofs.RealEndpoints.bounds_eq_some_iff` 的主干接口固定在 `ℚ` 上，故价格类型保持 `ℚ`。
在 `x buy = z.a.range.lo`、`buy < z.c.source.first`、`z.c.source.last < N` 以及第三段区间由观测前缀
`prefixOf x N` 的 `bounds?` 给出时，经 `weakSafety_exit_in_third_leg` 得第三段内严格晚于 `buy` 的不亏卖点。
同前一条，本定理不证明任意 `StageReader` 满足观测条件，也不证明选出首个同级中枢。 -/
theorem third_leg_of_observed (x : ℕ → ℚ) (z : Center ℚ) (buy N : ℕ)
    (b : x buy = z.a.range.lo) (before : buy < z.c.source.first) (bound : z.c.source.last < N)
    (obs : bounds? (prefixOf x N) z.c.source = some (z.c.range.lo, z.c.range.hi)) :
    ∃ t, buy < t ∧ z.c.source.first ≤ t ∧ t ≤ z.c.source.last ∧ x buy ≤ x t := by
  apply weakSafety_exit_in_third_leg x z buy b before
  have len : (prefixOf x N).length = N := by simp [prefixOf]
  have mem := ((Chan.Proofs.RealEndpoints.bounds_eq_some_iff (len.symm ▸ bound)).mp obs).2.1
  obtain ⟨j, hj, hval⟩ := List.mem_iff_getElem.mp mem
  let w := z.c.source
  change j < ((prefixOf x N).extract w.first (w.last + 1)).length at hj
  have hj' : j < w.last + 1 - w.first := by
    simp [List.extract, len] at hj
    exact hj.1
  change ∃ t, w.first ≤ t ∧ t ≤ w.last ∧ _
  refine ⟨w.first + j, by omega, by omega, ?_⟩
  change ((prefixOf x N).extract w.first (w.last + 1))[j] = _ at hval
  simpa [List.extract, prefixOf] using hval

private theorem center_start_lt_stop (z : Center ℚ) : z.start < z.stop := by
  simp [Center.stop, Center.cover]

/-- 来源票 #2322，L2（独审 `Scope.lean`，原名 `Audit2322.last_scope_is_singleton`）。
`DivGeometry.sameScope` 主干接口固定在 `ℚ` 上，故价格类型保持 `ℚ`。
对任意合法分解 `d`、起始坐标 `s`、前缀长度 `n` 与中枢 `z`，若外层 `(sameScope d s n).getLast? = some z`，
则以 `z.start` 重筛作用域必得单元素表 `sameScope d z.start n = [z]`。
此处陈述现行定义下的性质；#2556 已裁定：内部反转支登记未决，保持现行，现行写法仅经再离窗返回。 -/
theorem last_scope_is_singleton (d : Decomposition ℚ) (s n : Nat) (z : Center ℚ)
    (hz : (sameScope d s n).getLast? = some z) : sameScope d z.start n = [z] := by
  unfold sameScope at hz ⊢
  split at hz
  · simp at hz
  rename_i hno
  let zs := d.ledger.centers.filter (fun v => decide (s ≤ v.start))
  change zs.getLast? = some z at hz
  obtain ⟨pre, hpre⟩ := List.getLast?_eq_some_iff.mp hz
  have zin : z ∈ zs := hpre ▸ List.mem_append_right _ List.mem_cons_self
  have hsz : s ≤ z.start := of_decide_eq_true (List.mem_filter.mp zin).2
  have no' :
      d.marks.any (fun j => z.start < j && d.steps[j - 1]?.any (fun seg => seg.source.last + 1 < n)) =
        false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨j, hj, ha⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    obtain ⟨hlt, hseg⟩ := ha
    apply hno
    apply List.any_eq_true.mpr
    exact ⟨j, hj, by simp [lt_of_le_of_lt hsz hlt, hseg]⟩
  rw [no']
  simp only [Bool.false_eq_true, ite_false]
  have eq : d.ledger.centers.filter (fun v => decide (z.start ≤ v.start)) =
      zs.filter (fun v => decide (z.start ≤ v.start)) := by
    dsimp [zs]
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases h : z.start ≤ x.start
    · simp [h, le_trans hsz h]
    · simp [h]
  rw [eq, hpre, List.filter_append]
  have ordered := d.ledger.chronological.filter (fun v => decide (s ≤ v.start))
  change zs.Pairwise _ at ordered
  rw [hpre, List.pairwise_append] at ordered
  have gone : pre.filter (fun v => decide (z.start ≤ v.start)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    have hs := ordered.2.2 a ha z List.mem_cons_self
    simp [not_le.mpr (lt_of_lt_of_le (center_start_lt_stop a) hs)]
  simp [gone]

/-- 来源票 #2322，L2（盘点见证 `inventory/CloseoutWitnesses.lean`，原名 `Closeout2322.thm_second_branch_entry_always_none`）。
`DivFrame` 与 `consolWindowPair` 主干接口固定在 `ℚ` 上，故价格类型保持 `ℚ`。
当 `sameScope f.stage z.start h.length = [z]`（结合 `last_scope_is_singleton` 可由外层末枢直接推出）时，
`consolWindowPair f z.start side` 的第一分量（入枢窗）恒为 `none`。
本定理仅针对入枢窗，不排除第二分量（再离窗）触发 `internalReversal`（正例见
`ChanTest.Closeout2322Witnesses.internal_reversal_reachable`）；#2556 已裁定：内部反转支登记未决，保持现行，现行写法仅经再离窗返回。 -/
theorem second_branch_entry_always_none
    {rule : BlockRule.{0}} {depth : Nat} {h : List ℚ}
    (f : DivFrame rule depth h) (side : Dir) (z : Center ℚ)
    (hscope : sameScope f.stage z.start h.length = [z]) :
    (consolWindowPair f z.start side).1 = none := by
  unfold consolWindowPair
  rw [hscope]
  cases hopen : f.opened with
  | none => rfl
  | some j =>
    cases hspan : span? j (h.length - 1) with
    | none => simp [Id.run, hspan, pure]
    | some c =>
      cases hbd : bounds? h c with
      | none => simp [Id.run, hspan, hbd, pure]
      | some pq =>
        cases hout : h.getLast? with
        | none => simp [Id.run, hspan, hbd, pure]
        | some out =>
          simp only [Id.run, hspan, hbd]
          split
          · simp [pure, guard, Option.bind]
          · simp [pure]

end Chan.Proofs.DivergenceCloseout
