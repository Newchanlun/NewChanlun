module

public import Chan.Hypotheses.Dynamics
public import Chan.Proxy.Macd
public import Mathlib.Data.Rat.Floor
import Chan.Proofs.ProxyKernel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # 命名假设与条件定理

本文件收录 `Chan/Hypotheses/Dynamics.lean` 命名假设与带标签市场模型的定理及辅助定义，主题包括价格轨迹与 `EfficientPriceMarket`、`NonIdenticalTrading`，命名假设的正仿射或正缩放等变与 `halfPeakArea`，有时间上界的窗口内的越沿与带步长前提的落核，惯性假设下标准参数首值播种 MACD（`Chan/Proxy/Macd.lean` 的 `macdSeq`）的三条界，以及对抗延拓。
各条的前提以签名为准。 -/

@[expose] public section

namespace Chan.Proofs.HypothesesBasics

open Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Limits Chan.Defs.Order Chan.Defs.Path Chan.Defs.Signal
open Chan.Hypotheses Chan.Proxy

/-! ## 辅助定义 -/

/-- 正仿射换价 `p ↦ a * p + b`（`0 < a`）作用在闭区间 `Chan.Defs.Order.Bar ℚ` 上。 -/
def mapBarAffine (a b : ℚ) (ha : 0 < a) (z : Bar ℚ) : Bar ℚ :=
  ⟨a * z.lo + b, a * z.hi + b,
    add_le_add (mul_le_mul_of_nonneg_left z.ordered ha.le) le_rfl⟩

/-- 仿射换价 `p ↦ a * p + b`（定义本身不要求 `0 < a`）下的回复场变换：`p ↦ a * restore ((p - b) / a)`（在 `ℚ` 上当 `a = 0` 时取 `0`）。 -/
def mapRestoreAffine (a b : ℚ) (restore : ℚ → ℚ) (p : ℚ) : ℚ :=
  a * restore ((p - b) / a)

/-- 仿射换价 `p ↦ a * p + b`（定义本身不要求 `0 < a`）作用在单笔成交事件 `Chan.Hypotheses.OrderEvent` 上，保持参与者、买卖方向与成交数量不变，
仅将成交价变为 `a * e.price + b`。 -/
def mapOrderAffine (a b : ℚ) (e : OrderEvent) : OrderEvent :=
  { e with price := a * e.price + b }

/-- 仿射换价 `p ↦ a * p + b`（定义本身不要求 `0 < a`）作用在带标签市场 `Chan.Hypotheses.TaggedMarket` 上，保持参与者集合不变，
逐笔变换成交价并将开盘价变为 `a * m.openingPrice + b`。 -/
def mapMarketAffine (a b : ℚ) (m : TaggedMarket) : TaggedMarket where
  participants := m.participants
  tape := fun t => (m.tape t).map (mapOrderAffine a b)
  registered := by
    intro t e he
    rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩
    exact m.registered t e₀ he₀
  openingPrice := a * m.openingPrice + b

/-- 本文件构造的估值函数：取前缀 `pre` 末时刻成交列表中的最后一笔成交价；若 `pre` 为空或末时刻无成交，则返回 `0`（不向前追溯更早时刻）。 -/
def lastTradeValue (pre : List (List OrderEvent)) : ℚ :=
  ((pre.getLast?.bind List.getLast?).map OrderEvent.price).getD 0

/-- 由价格路径 `price` 与回复场 `restore` 构成的二阶差分残余推力，
与 `Chan.Hypotheses.DynamicsInputs.residual` 展开同式。 -/
def crossingResidual (price : InfPath ℚ) (restore : ℚ → ℚ) (t : ℕ) : ℚ :=
  (price (t + 2) - price (t + 1)) - (price (t + 1) - price t) - restore (price (t + 1))

/-- 按方向 `side` 将价格路径在 `onset + 1` 时刻超出离开侧核沿的距离投为有向距离。 -/
def directedEdgeDist (price : InfPath ℚ) (onset : ℕ) (side : Dir) (anchor : Bar ℚ) : ℚ :=
  match side with
  | .up => price (onset + 1) - anchor.hi
  | .down => anchor.lo - price (onset + 1)

/-- 按方向 `side` 将价格路径在 `onset` 至 `onset + 1` 步的离散速度投为有向初速。 -/
def directedOnsetVel (price : InfPath ℚ) (onset : ℕ) (side : Dir) : ℚ :=
  match side with
  | .up => price (onset + 1) - price onset
  | .down => price onset - price (onset + 1)

/-- 显式闭式自然数窗口上界：当有向离沿距离 `dist0 ≤ 0` 时取 `0`，
否则取 `max 1 (Nat.ceil (2 * max (max 0 (vel0 + budget)) dist0 / strength))`。 -/
def crossingWindowBound (dist0 vel0 budget strength : ℚ) : ℕ :=
  if dist0 ≤ 0 then 0
  else max 1 (Nat.ceil (2 * max (max 0 (vel0 + budget)) dist0 / strength))

/-- 以 `s` 的有向离沿距离 `directedEdgeDist`、有向初速 `directedOnsetVel`、
预算 `budget` 与回复强度 `s.minRestoringForce` 代入 `crossingWindowBound` 得到的自然数上界参数 `M`（窗口右端点为 `s.onset + 1 + closedWindow s budget`）。 -/
def closedWindow (s : DynamicsInputs) (budget : ℚ) : ℕ :=
  crossingWindowBound
    (directedEdgeDist s.price s.onset s.side s.anchor)
    (directedOnsetVel s.price s.onset s.side)
    budget s.minRestoringForce

/-- 标准参数 `(12, 26, 9)`、三线首值播种的 MACD 参数。 -/
def stdMacd : MacdParams := MacdParams.firstValue 12 26 9 (by decide)

end Chan.Proofs.HypothesesBasics

end

public section

namespace Chan.Proofs.HypothesesBasics

open Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Limits Chan.Defs.Order Chan.Defs.Path Chan.Defs.Signal
open Chan.Hypotheses Chan.Proxy Chan.Proofs.ProxyKernel

/-! ## 一、价格轨迹、`EfficientPriceMarket` 与 `NonIdenticalTrading` -/

private theorem prefixOf_getLast? {α : Type*} (f : ℕ → α) (t : ℕ) :
    (prefixOf f (t + 1)).getLast? = some (f t) := by
  rw [List.getLast?_eq_getElem?]
  have hlen : (prefixOf f (t + 1)).length = t + 1 := by simp [prefixOf]
  rw [hlen, Nat.add_sub_cancel, List.getElem?_eq_getElem (by omega)]
  simp only [prefixOf, List.getElem_ofFn]

/-- 对任意价格轨迹 `x : InfPath ℚ`，存在带标签市场 `m` 使其成交价投影 `tradePrice m` 等于 `x`，
在本文件构造的估值函数 `lastTradeValue` 下满足 `EfficientPriceMarket m lastTradeValue`，
同时满足 `NonIdenticalTrading m`。 -/
theorem exists_efficient_nonIdentical_market_for_path (x : InfPath ℚ) :
    ∃ m : TaggedMarket,
      tradePrice m = x ∧
      EfficientPriceMarket m lastTradeValue ∧
      NonIdenticalTrading m := by
  let m : TaggedMarket := {
    participants := {⟨0⟩, ⟨1⟩}
    tape := fun t => if t = 0 then [⟨⟨0⟩, .up, x 0, 1⟩] else [⟨⟨1⟩, .up, x t, 1⟩]
    registered := by
      intro t e he
      by_cases h0 : t = 0
      · simp only [h0, ↓reduceIte, List.mem_singleton] at he
        subst he; simp
      · simp only [h0, ↓reduceIte, List.mem_singleton] at he
        subst he; simp
    openingPrice := x 0
  }
  have htp : tradePrice m = x := by
    funext t
    cases t with
    | zero => simp [tradePrice, m]
    | succ k => simp [tradePrice, m]
  refine ⟨m, htp, ?_, ?_⟩
  · intro t
    rw [congrFun htp t]
    unfold lastTradeValue
    rw [prefixOf_getLast?]
    cases t with
    | zero => simp [m]
    | succ k => simp [m]
  · refine ⟨0, 1, ⟨⟨0⟩, .up, x 0, 1⟩, by simp [m],
      ⟨⟨1⟩, .up, x 1, 1⟩, by simp [m], by simp, ?_⟩
    intro other hmem hpart
    simp only [m, ↓reduceIte, List.mem_singleton] at hmem
    subst hmem
    simp at hpart

/-- 对任意价格轨迹 `x : InfPath ℚ`，存在带标签市场 `m` 使其成交价投影 `tradePrice m` 等于 `x`，
在本文件构造的估值函数 `lastTradeValue` 下满足 `EfficientPriceMarket m lastTradeValue`，
且满足 `¬ NonIdenticalTrading m`。 -/
theorem exists_efficient_identical_market_for_path (x : InfPath ℚ) :
    ∃ m : TaggedMarket,
      tradePrice m = x ∧
      EfficientPriceMarket m lastTradeValue ∧
      ¬ NonIdenticalTrading m := by
  let m : TaggedMarket := {
    participants := {⟨0⟩}
    tape := fun t => [⟨⟨0⟩, .up, x t, 1⟩]
    registered := by
      intro t e he
      simp only [List.mem_singleton] at he
      subst he; simp
    openingPrice := x 0
  }
  have htp : tradePrice m = x := by
    funext t
    cases t <;> simp [tradePrice, m]
  refine ⟨m, htp, ?_, ?_⟩
  · intro t
    rw [congrFun htp t]
    unfold lastTradeValue
    rw [prefixOf_getLast?]
    simp [m]
  · rintro ⟨t, u, a, ha, b, hb, hne, _⟩
    simp only [m, List.mem_singleton] at ha hb
    subst ha; subst hb
    exact hne rfl

/-- 估值函数不固定时的可满足性：对任意带标签市场 `m : TaggedMarket`，
均存在估值函数 `value : List (List OrderEvent) → ℚ`（此处 `value` 随 `m` 存在量词选取，
不固定为 `lastTradeValue`）使 `EfficientPriceMarket m value` 成立。 -/
theorem efficientPriceMarket_exists_value (m : TaggedMarket) :
    ∃ value : List (List OrderEvent) → ℚ, EfficientPriceMarket m value := by
  refine ⟨fun pre => tradePrice m (pre.length - 1), fun t => ?_⟩
  simp [prefixOf]

/-! ## 二、命名假设的仿射与缩放等变引理及 `halfPeakArea` 性质 -/

/-- `LivenessHyp` 的正仿射（正缩放加平移 `i ↦ a * x i + b`，`0 < a`）等变引理：若对所有 `t : ℕ`，
读层器 `readStage'` 在换价前缀 `prefixOf (fun i => a * x i + b) (t + 1)` 与 `readStage` 在原前缀 `prefixOf x (t + 1)` 的第 `depth` 层段表中具有相同的 `(s.source, s.dir)` 成员集合，
则二者在相同 `depth` 与 `bound` 下满足 `LivenessHyp` 等价。 -/
theorem livenessHyp_posAffine_iff
    (rule rule' : BlockRule.{0})
    (readStage : StageReader ℚ rule) (readStage' : StageReader ℚ rule')
    (depth bound : ℕ) (x : InfPath ℚ) (a b : ℚ) (ha : 0 < a)
    (hsteps : ∀ (t : ℕ) (src : Span) (d : Dir),
      (∃ s ∈ (readStage' depth (prefixOf (fun i => a * x i + b) (t + 1))).val.steps,
        s.source = src ∧ s.dir = d) ↔
      (∃ s ∈ (readStage depth (prefixOf x (t + 1))).val.steps,
        s.source = src ∧ s.dir = d)) :
    LivenessHyp rule' readStage' depth bound (fun i => a * x i + b) ↔
      LivenessHyp rule readStage depth bound x := by
  constructor
  · intro h since side
    obtain ⟨t, ht, s', hs', h1, h2, hdir, hcmp⟩ := h since side
    obtain ⟨s, hs, hsrc, hd⟩ := (hsteps t s'.source side).mp ⟨s', hs', rfl, hdir⟩
    refine ⟨t, ht, s, hs, by rwa [hsrc], by rwa [hsrc], hd, ?_⟩
    rw [hsrc]
    cases side <;> dsimp only at hcmp ⊢ <;> nlinarith
  · intro h since side
    obtain ⟨t, ht, s, hs, h1, h2, hdir, hcmp⟩ := h since side
    obtain ⟨s', hs', hsrc, hd⟩ := (hsteps t s.source side).mpr ⟨s, hs, rfl, hdir⟩
    refine ⟨t, ht, s', hs', by rwa [hsrc], by rwa [hsrc], hd, ?_⟩
    rw [hsrc]
    cases side <;> dsimp only at hcmp ⊢ <;> nlinarith

/-- `InertiaHyp` 的正仿射等变引理：当 `0 < a` 时，换价路径 `t ↦ a * x t + b`
在缩放上界 `a * cap` 下满足 `InertiaHyp`，当且仅当原路径 `x` 在 `cap` 下满足 `InertiaHyp`。 -/
theorem inertiaHyp_posAffine_iff (x : InfPath ℚ) (cap a b : ℚ) (ha : 0 < a) :
    InertiaHyp (fun t => a * x t + b) (a * cap) ↔ InertiaHyp x cap := by
  have hdiff : ∀ t : ℕ,
      |((a * x (t + 2) + b) - (a * x (t + 1) + b)) -
        ((a * x (t + 1) + b) - (a * x t + b))| =
      a * |(x (t + 2) - x (t + 1)) - (x (t + 1) - x t)| := by
    intro t
    have heq : ((a * x (t + 2) + b) - (a * x (t + 1) + b)) -
        ((a * x (t + 1) + b) - (a * x t + b)) =
        a * ((x (t + 2) - x (t + 1)) - (x (t + 1) - x t)) := by ring
    rw [heq, abs_mul, abs_of_pos ha]
  unfold InertiaHyp
  constructor <;> rintro ⟨h0, hall⟩ <;> refine ⟨by nlinarith, fun t => ?_⟩
  · have ht := hall t
    rw [hdiff t] at ht
    nlinarith
  · have ht := hall t
    rw [hdiff t]
    nlinarith

/-- `ExhaustionHyp` 的正比例缩放等变引理：当 `0 < a` 时，缩放推力 `t ↦ a * thrust t`
在缩放预算 `a * budget` 下满足 `ExhaustionHyp`，当且仅当原推力在 `budget` 下满足 `ExhaustionHyp`。 -/
theorem exhaustionHyp_posScale_iff (thrust : InfPath ℚ) (side : Dir) (onset : ℕ)
    (budget a : ℚ) (ha : 0 < a) :
    ExhaustionHyp (fun t => a * thrust t) side onset (a * budget) ↔
      ExhaustionHyp thrust side onset budget := by
  have hmax : ∀ u : ℚ, max (0 : ℚ) (a * u) = a * max 0 u := by
    intro u
    rcases le_total 0 u with hu | hu
    · rw [max_eq_right (mul_nonneg ha.le hu), max_eq_right hu]
    · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha.le hu), max_eq_left hu, mul_zero]
  unfold ExhaustionHyp
  cases side with
  | up =>
    have hsum : ∀ n : ℕ,
        (Finset.range n).sum (fun i => max (0 : ℚ) (a * thrust (onset + i))) =
        a * (Finset.range n).sum (fun i => max (0 : ℚ) (thrust (onset + i))) := by
      intro n
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hmax (thrust (onset + i))
    constructor <;> rintro ⟨h0, hall⟩ <;> refine ⟨by nlinarith, fun n => ?_⟩
    · have hn := hall n; dsimp only at hn; rw [hsum n] at hn; dsimp only; nlinarith
    · have hn := hall n; dsimp only at hn ⊢; rw [hsum n]; nlinarith
  | down =>
    have hsum : ∀ n : ℕ,
        (Finset.range n).sum (fun i => max (0 : ℚ) (-(a * thrust (onset + i)))) =
        a * (Finset.range n).sum (fun i => max (0 : ℚ) (-thrust (onset + i))) := by
      intro n
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show -(a * thrust (onset + i)) = a * (-thrust (onset + i)) by ring]
      exact hmax (-thrust (onset + i))
    constructor <;> rintro ⟨h0, hall⟩ <;> refine ⟨by nlinarith, fun n => ?_⟩
    · have hn := hall n; dsimp only at hn; rw [hsum n] at hn; dsimp only; nlinarith
    · have hn := hall n; dsimp only at hn ⊢; rw [hsum n]; nlinarith

/-- 残余推力版 `ExhaustionHyp` 的正仿射等变引理：当 `0 < a` 时，将价格作 `p ↦ a * p + b`
且回复场作共变变换 `mapRestoreAffine a b restore`，所得残余推力在 `a * budget` 下满足
`ExhaustionHyp` 当且仅当原残余推力在 `budget` 下满足 `ExhaustionHyp`。 -/
theorem exhaustionHyp_residual_posAffine_iff (price : InfPath ℚ) (restore : ℚ → ℚ)
    (side : Dir) (onset : ℕ) (budget a b : ℚ) (ha : 0 < a) :
    ExhaustionHyp (crossingResidual (fun t => a * price t + b) (mapRestoreAffine a b restore))
        side onset (a * budget) ↔
      ExhaustionHyp (crossingResidual price restore) side onset budget := by
  have hres : crossingResidual (fun t => a * price t + b) (mapRestoreAffine a b restore) =
      fun t => a * crossingResidual price restore t := by
    funext t
    unfold crossingResidual mapRestoreAffine
    have hdiv : ((a * price (t + 1) + b) - b) / a = price (t + 1) := by
      have ha0 : a ≠ 0 := ne_of_gt ha
      field_simp [ha0]
      ring
    rw [hdiv]
    ring
  rw [hres]
  exact exhaustionHyp_posScale_iff (crossingResidual price restore) side onset budget a ha

/-- `PullbackHyp` 的正仿射等变引理：当 `0 < a` 时，换价区间 `mapBarAffine a b ha zone`、
共变回复场 `mapRestoreAffine a b restore` 与缩放强度 `a * strength` 满足 `PullbackHyp`，
当且仅当原三元组满足 `PullbackHyp`。 -/
theorem pullbackHyp_posAffine_iff (zone : Bar ℚ) (restore : ℚ → ℚ) (strength a b : ℚ) (ha : 0 < a) :
    PullbackHyp (mapBarAffine a b ha zone) (mapRestoreAffine a b restore) (a * strength) ↔
      PullbackHyp zone restore strength := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  unfold PullbackHyp mapBarAffine mapRestoreAffine
  constructor
  · rintro ⟨hs, hall⟩
    refine ⟨by nlinarith, fun p => ⟨fun hlo => ?_, fun hhi => ?_⟩⟩
    · have hp := (hall (a * p + b)).1 (by dsimp only; nlinarith)
      have hdiv : ((a * p + b) - b) / a = p := by field_simp [ha0]; ring
      rw [hdiv] at hp
      nlinarith
    · have hp := (hall (a * p + b)).2 (by dsimp only; nlinarith)
      have hdiv : ((a * p + b) - b) / a = p := by field_simp [ha0]; ring
      rw [hdiv] at hp
      nlinarith
  · rintro ⟨hs, hall⟩
    refine ⟨by nlinarith, fun p => ⟨fun hlo => ?_, fun hhi => ?_⟩⟩
    · have hpq : a * ((p - b) / a) + b = p := by field_simp [ha0]; ring
      have hq : (p - b) / a < zone.lo := by dsimp only at hlo; nlinarith
      have h1 := (hall ((p - b) / a)).1 hq
      nlinarith
    · have hpq : a * ((p - b) / a) + b = p := by field_simp [ha0]; ring
      have hq : zone.hi < (p - b) / a := by dsimp only at hhi; nlinarith
      have h2 := (hall ((p - b) / a)).2 hq
      nlinarith

/-- `LinearPullbackHyp` 的正仿射等变引理：当 `0 < a` 时，在换价区间与共变回复场下，
无量纲劲度系数 `κ` 不变、误差项缩放为 `a * slack`，所得 `LinearPullbackHyp` 与原式等价。 -/
theorem linearPullbackHyp_posAffine_iff (zone : Bar ℚ) (restore : ℚ → ℚ)
    (κ slack a b : ℚ) (ha : 0 < a) :
    LinearPullbackHyp (mapBarAffine a b ha zone) (mapRestoreAffine a b restore) κ (a * slack) ↔
      LinearPullbackHyp zone restore κ slack := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  unfold LinearPullbackHyp mapBarAffine mapRestoreAffine
  constructor
  · rintro ⟨hκ, hslack, hall⟩
    refine ⟨hκ, by nlinarith, fun p => ⟨fun hlo => ?_, fun hhi => ?_⟩⟩
    · have hp := (hall (a * p + b)).1 (by dsimp only; nlinarith)
      have hdiv : ((a * p + b) - b) / a = p := by field_simp [ha0]; ring
      rw [hdiv] at hp
      have hlhs : κ * (a * zone.lo + b - (a * p + b)) - a * slack =
          a * (κ * (zone.lo - p) - slack) := by ring
      dsimp only at hp
      rw [hlhs] at hp
      nlinarith
    · have hp := (hall (a * p + b)).2 (by dsimp only; nlinarith)
      have hdiv : ((a * p + b) - b) / a = p := by field_simp [ha0]; ring
      rw [hdiv] at hp
      have hrhs : -(κ * (a * p + b - (a * zone.hi + b))) + a * slack =
          a * (-(κ * (p - zone.hi)) + slack) := by ring
      dsimp only at hp
      rw [hrhs] at hp
      nlinarith
  · rintro ⟨hκ, hslack, hall⟩
    refine ⟨hκ, by nlinarith, fun p => ⟨fun hlo => ?_, fun hhi => ?_⟩⟩
    · have hpq : a * ((p - b) / a) + b = p := by field_simp [ha0]; ring
      have hq : (p - b) / a < zone.lo := by dsimp only at hlo; nlinarith
      have h1 := (hall ((p - b) / a)).1 hq
      have hlhs : κ * (a * zone.lo + b - p) - a * slack =
          a * (κ * (zone.lo - (p - b) / a) - slack) := by
        field_simp [ha0]; ring
      dsimp only
      rw [hlhs]
      nlinarith
    · have hpq : a * ((p - b) / a) + b = p := by field_simp [ha0]; ring
      have hq : zone.hi < (p - b) / a := by dsimp only at hhi; nlinarith
      have h2 := (hall ((p - b) / a)).2 hq
      have hrhs : -(κ * (p - (a * zone.hi + b))) + a * slack =
          a * (-(κ * ((p - b) / a - zone.hi)) + slack) := by
        field_simp [ha0]; ring
      dsimp only
      rw [hrhs]
      nlinarith

private theorem isChain_le_map_pos (l : List ℚ) (a : ℚ) (ha : 0 < a) :
    (l.map (a * ·)).IsChain (· ≤ ·) ↔ l.IsChain (· ≤ ·) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [List.map_cons, List.isChain_cons_cons] at ih ⊢
      constructor <;> rintro ⟨hxy, hrest⟩
      · exact ⟨by nlinarith, ih.mp hrest⟩
      · exact ⟨by nlinarith, ih.mpr hrest⟩

/-- `SymUnimodalBarGroupHyp` 的正比例缩放（不含平移）等变引理：当 `0 < a` 时，对任意有理列表 `heights : List ℚ`，
按 `a` 缩放后的列表 `heights.map (a * ·)` 满足 `SymUnimodalBarGroupHyp` 当且仅当原列表 `heights` 满足 `SymUnimodalBarGroupHyp`。 -/
theorem symUnimodalBarGroupHyp_posScale_iff (heights : List ℚ) (a : ℚ) (ha : 0 < a) :
    SymUnimodalBarGroupHyp (heights.map (a * ·)) ↔ SymUnimodalBarGroupHyp heights := by
  have hinj : Function.Injective (a * · : ℚ → ℚ) := fun x y h =>
    mul_left_cancel₀ (ne_of_gt ha) h
  unfold SymUnimodalBarGroupHyp
  rw [List.length_map, ← List.map_reverse, ← List.map_take, isChain_le_map_pos _ a ha]
  constructor
  · rintro ⟨hne, hrev, hnn, hch⟩
    refine ⟨fun hnil => hne (by simp [hnil]), List.map_injective_iff.mpr hinj hrev, ?_, hch⟩
    intro x hx
    have hax := hnn (a * x) (List.mem_map_of_mem hx)
    nlinarith
  · rintro ⟨hne, hrev, hnn, hch⟩
    refine ⟨fun hnil => hne (List.map_eq_nil_iff.mp hnil), congrArg (List.map (a * ·)) hrev, ?_, hch⟩
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact mul_nonneg ha.le (hnn x hx)

private theorem list_sum_map_mul (l : List ℚ) (a : ℚ) :
    (l.map (a * ·)).sum = a * l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

/-- `halfPeakArea` 的齐次缩放引理：对任意有理缩放因子 `a`，缩放后柱列的半组面积等于 `a` 乘原半组面积。 -/
theorem halfPeakArea_scale (heights : List ℚ) (a : ℚ) :
    halfPeakArea (heights.map (a * ·)) = a * halfPeakArea heights := by
  unfold halfPeakArea
  dsimp only
  rw [List.length_map, ← List.map_take, list_sum_map_mul, List.getElem?_map]
  cases heights[heights.length / 2]? with
  | none => split_ifs <;> simp
  | some v => split_ifs <;> simp; ring

/-- 对称柱列的两倍半组面积恒等式：只要 `heights = heights.reverse`（不要求非空、非负或单峰），
整列之和等于 `2 * halfPeakArea heights`。 -/
theorem sum_eq_two_mul_halfPeakArea_of_reverse (heights : List ℚ) (hsym : heights = heights.reverse) :
    heights.sum = 2 * halfPeakArea heights := by
  unfold halfPeakArea
  dsimp only
  set k := heights.length / 2 with hk_def
  have hsplit : heights.sum = (heights.take k).sum + (heights.drop k).sum := by
    conv_lhs => rw [← List.take_append_drop k heights]
    rw [List.sum_append]
  have hrev_drop : (heights.drop k).reverse = heights.take (heights.length - k) := by
    have h1 : heights.reverse = (heights.drop k).reverse ++ (heights.take k).reverse := by
      conv_lhs => rw [← List.take_append_drop k heights]
      rw [List.reverse_append]
    have hlen : (heights.drop k).reverse.length = heights.length - k := by simp
    have h2 : heights.reverse.take (heights.length - k) = (heights.drop k).reverse := by
      rw [h1, ← hlen, List.take_left]
    rw [← h2, ← hsym]
  have hdrop_sum : (heights.drop k).sum = (heights.take (heights.length - k)).sum := by
    rw [← List.sum_reverse, hrev_drop]
  rw [hsplit, hdrop_sum]
  by_cases hodd : heights.length % 2 = 1
  · simp only [hodd, ↓reduceIte]
    have hk_lt : k < heights.length := by omega
    have hsub : heights.length - k = k + 1 := by omega
    rw [hsub, List.take_add_one, List.getElem?_eq_getElem hk_lt]
    simp only [Option.toList_some, List.sum_append, List.sum_cons, List.sum_nil, add_zero,
      Option.getD_some]
    ring
  · simp only [hodd, ↓reduceIte, add_zero]
    have hsub : heights.length - k = k := by omega
    rw [hsub]
    ring

/-- `DivReturnsToCenterHyp` 的正仿射等变引理：当 `0 < a`，两个输入 `s, s'` 在换价关系
`s'.price = t ↦ a * s.price t + b`、`s'.onset = s.onset`、`s'.side = s.side`、
`s'.anchor = mapBarAffine a b ha s.anchor` 下对齐，且在 `s.onset + 1` 前缀上背驰判据与最近枢配准
各自真值等价时，`DivReturnsToCenterHyp s' q'` 与 `DivReturnsToCenterHyp s q` 等价。 -/
theorem divReturnsToCenterHyp_posAffine_iff (s s' : DynamicsInputs)
    (q q' : History ℚ → Decomposition ℚ → Dir → Prop)
    (a b : ℚ) (ha : 0 < a)
    (hprice : s'.price = fun t => a * s.price t + b)
    (honset : s'.onset = s.onset)
    (hside : s'.side = s.side)
    (hanchor : s'.anchor = mapBarAffine a b ha s.anchor)
    (hq : q' (prefixOf s'.price (s'.onset + 1))
          (s'.readStage s'.depth (prefixOf s'.price (s'.onset + 1))).val s'.side ↔
        q (prefixOf s.price (s.onset + 1))
          (s.readStage s.depth (prefixOf s.price (s.onset + 1))).val s.side)
    (hreg : (∃ z, (s'.readStage s'.depth (prefixOf s'.price (s'.onset + 1))).val.recent 0
            (s'.readStage s'.depth (prefixOf s'.price (s'.onset + 1))).val.steps.length = some z ∧
            z.core = s'.anchor) ↔
          (∃ z, (s.readStage s.depth (prefixOf s.price (s.onset + 1))).val.recent 0
            (s.readStage s.depth (prefixOf s.price (s.onset + 1))).val.steps.length = some z ∧
            z.core = s.anchor)) :
    DivReturnsToCenterHyp s' q' ↔ DivReturnsToCenterHyp s q := by
  unfold DivReturnsToCenterHyp
  dsimp only
  constructor
  · intro h hqs hregs
    obtain ⟨t, ht, hcross⟩ := h (hq.mpr hqs) (hreg.mpr hregs)
    refine ⟨t, by omega, ?_⟩
    rw [hside, hprice, hanchor, mapBarAffine] at hcross
    cases hsd : s.side with
    | up =>
      simp only [hsd] at hcross ⊢
      nlinarith
    | down =>
      simp only [hsd] at hcross ⊢
      nlinarith
  · intro h hqs' hregs'
    obtain ⟨t, ht, hcross⟩ := h (hq.mp hqs') (hreg.mp hregs')
    refine ⟨t, by omega, ?_⟩
    rw [hside, hprice, hanchor, mapBarAffine]
    cases hsd : s.side with
    | up =>
      simp only [hsd] at hcross ⊢
      nlinarith
    | down =>
      simp only [hsd] at hcross ⊢
      nlinarith

/-- `tradePrice` 的仿射等变引理：对任意 `a b : ℚ` 与市场 `m`，变换后市场的逐时刻成交价
等于 `a * tradePrice m t + b`。 -/
theorem tradePrice_mapMarketAffine (m : TaggedMarket) (a b : ℚ) (t : ℕ) :
    tradePrice (mapMarketAffine a b m) t = a * tradePrice m t + b := by
  induction t with
  | zero =>
    simp only [tradePrice, mapMarketAffine, List.getLast?_map]
    cases (m.tape 0).getLast? <;> simp [mapOrderAffine]
  | succ k ih =>
    rw [tradePrice, tradePrice, ih]
    change (((m.tape (k + 1)).map (mapOrderAffine a b)).getLast?.map OrderEvent.price).getD
        (a * tradePrice m k + b) = _
    rw [List.getLast?_map]
    cases (m.tape (k + 1)).getLast? <;> simp [mapOrderAffine]

/-- `EfficientPriceMarket` 的正仿射等变引理：当 `0 < a` 且估值函数 `value'` 在换价成交带前缀上
满足 `value' (prefixOf (mapMarketAffine a b m).tape (t + 1)) = a * value (prefixOf m.tape (t + 1)) + b` 时，
换价市场对 `value'` 满足 `EfficientPriceMarket` 当且仅当原市场对 `value` 满足 `EfficientPriceMarket`。 -/
theorem efficientPriceMarket_posAffine_iff (m : TaggedMarket)
    (value value' : List (List OrderEvent) → ℚ) (a b : ℚ) (ha : 0 < a)
    (hval : ∀ t, value' (prefixOf (mapMarketAffine a b m).tape (t + 1)) =
      a * value (prefixOf m.tape (t + 1)) + b) :
    EfficientPriceMarket (mapMarketAffine a b m) value' ↔
      EfficientPriceMarket m value := by
  unfold EfficientPriceMarket
  constructor
  · intro h t
    have ht := h t
    rw [tradePrice_mapMarketAffine, hval t] at ht
    exact mul_left_cancel₀ (ne_of_gt ha) (add_right_cancel ht)
  · intro h t
    rw [tradePrice_mapMarketAffine, hval t, h t]

/-- `NonIdenticalTrading` 的仿射不变引理：对任意 `a b : ℚ` 与市场 `m`，换价市场 `mapMarketAffine a b m`（仅变换成交价与开盘价，
不改变各时刻成交事件的参与者与方向）满足 `NonIdenticalTrading` 当且仅当 `m` 满足 `NonIdenticalTrading`。 -/
theorem nonIdenticalTrading_mapMarketAffine_iff (m : TaggedMarket) (a b : ℚ) :
    NonIdenticalTrading (mapMarketAffine a b m) ↔ NonIdenticalTrading m := by
  unfold NonIdenticalTrading
  constructor
  · rintro ⟨t, u, ea, hea, eb, heb, hne, hall⟩
    rcases List.mem_map.mp hea with ⟨ea₀, hea₀, rfl⟩
    rcases List.mem_map.mp heb with ⟨eb₀, heb₀, rfl⟩
    exact ⟨t, u, ea₀, hea₀, eb₀, heb₀, hne,
      fun other hmem hpart => hall (mapOrderAffine a b other) (List.mem_map_of_mem hmem) hpart⟩
  · rintro ⟨t, u, ea₀, hea₀, eb₀, heb₀, hne, hall⟩
    refine ⟨t, u, mapOrderAffine a b ea₀, List.mem_map_of_mem hea₀,
      mapOrderAffine a b eb₀, List.mem_map_of_mem heb₀, hne, ?_⟩
    intro other hmem hpart
    rcases List.mem_map.mp hmem with ⟨other₀, hmem₀, rfl⟩
    exact hall other₀ hmem₀ hpart

/-! ## 三、有时间上界的窗口内越沿与带步长界的落核 -/

private theorem sum_range_succ_cast (M : ℕ) :
    (∑ j ∈ Finset.range M, ((j + 1 : ℕ) : ℚ)) = ((M * (M + 1) : ℕ) : ℚ) / 2 := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem scalar_crossing_quadratic (x f : ℕ → ℚ) (edge c B : ℚ) (M : ℕ)
    (budget : ∀ n, (Finset.range n).sum (fun i => max 0 (f i)) ≤ B)
    (step : ∀ i, edge < x (i + 1) →
      (x (i + 2) - x (i + 1)) - (x (i + 1) - x i) ≤ max 0 (f i) - c)
    (hquad : (x 1 - edge) + (M : ℚ) * ((x 1 - x 0) + B) -
      c * ((M * (M + 1) : ℕ) : ℚ) / 2 ≤ 0) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 1 + M ∧ x n ≤ edge := by
  by_contra! outside
  let v (i : ℕ) := x (i + 1) - x i
  have hv (k : ℕ) (hk : k ≤ M) : v k ≤ v 0 + B - (k : ℚ) * c := by
    have hle : (Finset.range k).sum (fun i => v (i + 1) - v i) ≤
        (Finset.range k).sum (fun i => max 0 (f i) - c) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i < k := Finset.mem_range.mp hi
      exact step i (outside (i + 1) (Nat.succ_pos i) (by omega))
    rw [Finset.sum_range_sub v k, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hle
    have hb := budget k
    linarith
  have hsum_step : (Finset.range M).sum (fun j => x (j + 2) - x (j + 1)) ≤
      (Finset.range M).sum (fun j => (v 0 + B) - ((j + 1 : ℕ) : ℚ) * c) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' : j < M := Finset.mem_range.mp hj
    exact hv (j + 1) (by omega)
  have htele : (Finset.range M).sum (fun j => x (j + 2) - x (j + 1)) = x (M + 1) - x 1 := by
    simpa [Nat.add_assoc] using Finset.sum_range_sub (fun j => x (j + 1)) M
  rw [htele, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_mul, sum_range_succ_cast] at hsum_step
  have hout := outside (M + 1) (by omega) (by omega)
  dsimp only [v] at hsum_step
  linarith

/-- 显式二次截止时刻越沿定理：若残余推力 `crossingResidual price restore` 满足 `ExhaustionHyp`（方向 `side`、起始时刻 `onset`、
预算 `budget`），回复场满足 `PullbackHyp anchor restore strength`，
且自然数 `M` 满足 `directedEdgeDist price onset side anchor + M * (directedOnsetVel price onset side + budget) - strength * (M * (M + 1)) / 2 ≤ 0`，
则存在 `t` 满足 `onset < t ∧ t ≤ onset + 1 + M` 且按 `side` 越过或触及离开侧核沿（`.up` 为 `price t ≤ anchor.hi`，
`.down` 为 `anchor.lo ≤ price t`）；结论是越沿，不要求落核。 -/
theorem crossing_in_quadratic_window
    (price : InfPath ℚ) (onset : ℕ) (side : Dir) (anchor : Bar ℚ)
    (restore : ℚ → ℚ) (budget strength : ℚ) (M : ℕ)
    (he : ExhaustionHyp (crossingResidual price restore) side onset budget)
    (hp : PullbackHyp anchor restore strength)
    (hquad : directedEdgeDist price onset side anchor +
        (M : ℚ) * (directedOnsetVel price onset side + budget) -
        strength * ((M * (M + 1) : ℕ) : ℚ) / 2 ≤ 0) :
    ∃ t : ℕ, onset < t ∧ t ≤ onset + 1 + M ∧
      match side with
      | .up => price t ≤ anchor.hi
      | .down => anchor.lo ≤ price t := by
  rcases hp with ⟨_, hr⟩
  cases side with
  | up =>
    have hb := he.2
    obtain ⟨n, hn1, hn2, hx⟩ := scalar_crossing_quadratic (fun i => price (onset + i))
      (fun i => crossingResidual price restore (onset + i))
      anchor.hi strength budget M hb (by
        intro i hout
        have hrest := (hr _).2 hout
        have hm := le_max_right (0 : ℚ) (crossingResidual price restore (onset + i))
        unfold crossingResidual at hm ⊢
        simp only [Nat.add_assoc] at hm ⊢
        linarith) (by
        simpa [directedEdgeDist, directedOnsetVel] using hquad)
    exact ⟨onset + n, by omega, by omega, hx⟩
  | down =>
    have hb := he.2
    obtain ⟨n, hn1, hn2, hx⟩ := scalar_crossing_quadratic (fun i => -price (onset + i))
      (fun i => -crossingResidual price restore (onset + i))
      (-anchor.lo) strength budget M hb (by
        intro i hout
        have hrest := (hr _).1 (neg_lt_neg_iff.mp hout)
        have hm := le_max_right (0 : ℚ) (-crossingResidual price restore (onset + i))
        unfold crossingResidual at hm ⊢
        simp only [Nat.add_assoc] at hm ⊢
        linarith) (by
        have hq : (-price (onset + 1) - -anchor.lo) +
            (M : ℚ) * ((-price (onset + 1) - -price (onset + 0)) + budget) -
            strength * ((M * (M + 1) : ℕ) : ℚ) / 2 =
            directedEdgeDist price onset .down anchor +
            (M : ℚ) * (directedOnsetVel price onset .down + budget) -
            strength * ((M * (M + 1) : ℕ) : ℚ) / 2 := by
          simp only [directedEdgeDist, directedOnsetVel, Nat.add_zero]
          ring
        linarith)
    exact ⟨onset + n, by omega, by omega, neg_le_neg_iff.mp hx⟩

/-- 闭式窗口上界 `crossingWindowBound` 满足二次截止不等式：
只要 `0 < strength`，令 `M := crossingWindowBound dist0 vel0 budget strength`，
则 `dist0 + M * (vel0 + budget) - strength * (M * (M + 1)) / 2 ≤ 0`。 -/
theorem crossingWindowBound_satisfies_quadratic (dist0 vel0 budget strength : ℚ)
    (hs : 0 < strength) :
    let M := crossingWindowBound dist0 vel0 budget strength
    dist0 + (M : ℚ) * (vel0 + budget) - strength * ((M * (M + 1) : ℕ) : ℚ) / 2 ≤ 0 := by
  dsimp only
  unfold crossingWindowBound
  by_cases hd : dist0 ≤ 0
  · simp [hd]
  · simp only [hd, ↓reduceIte]
    set A : ℚ := max (max 0 (vel0 + budget)) dist0
    set M : ℕ := max 1 (Nat.ceil (2 * A / strength))
    have hA_vel : vel0 + budget ≤ A := le_trans (le_max_right 0 (vel0 + budget)) (le_max_left _ dist0)
    have hA_dist : dist0 ≤ A := le_max_right _ dist0
    have hM_ge1 : (1 : ℚ) ≤ (M : ℚ) := by
      exact_mod_cast le_max_left 1 (Nat.ceil (2 * A / strength))
    have hM_ceil : 2 * A / strength ≤ (M : ℚ) := by
      have hc : 2 * A / strength ≤ (Nat.ceil (2 * A / strength) : ℚ) := Nat.le_ceil _
      have hm : (Nat.ceil (2 * A / strength) : ℚ) ≤ (M : ℚ) := by
        exact_mod_cast le_max_right 1 (Nat.ceil (2 * A / strength))
      linarith
    have hM_mul : 2 * A ≤ strength * (M : ℚ) := by
      have h := (div_le_iff₀ hs).mp hM_ceil
      linarith
    push_cast
    nlinarith

/-- `DynamicsInputs` 接口上的显式闭式窗口越沿定理：
在 `ExhaustionHyp s.residual s.side s.onset budget` 与
`PullbackHyp s.anchor s.restore s.minRestoringForce` 下，
存在 `t` 满足 `s.onset < t ∧ t ≤ s.onset + 1 + crossingWindowBound ...` 且按 `s.side` 越过或触及离开侧核沿。
结论是越过或触及离开侧核沿，不要求落入闭核。 -/
theorem crossing_in_closed_window (s : DynamicsInputs) (budget : ℚ)
    (he : ExhaustionHyp s.residual s.side s.onset budget)
    (hp : PullbackHyp s.anchor s.restore s.minRestoringForce) :
    let M := crossingWindowBound
      (directedEdgeDist s.price s.onset s.side s.anchor)
      (directedOnsetVel s.price s.onset s.side)
      budget s.minRestoringForce
    ∃ t : ℕ, s.onset < t ∧ t ≤ s.onset + 1 + M ∧
      match s.side with
      | .up => s.price t ≤ s.anchor.hi
      | .down => s.anchor.lo ≤ s.price t := by
  dsimp only
  rcases s with ⟨_, _, _, price, onset, side, anchor, restore, _, _, mrf, _⟩
  cases side with
  | up =>
    exact crossing_in_quadratic_window price onset .up anchor restore budget mrf _ he hp
      (crossingWindowBound_satisfies_quadratic _ _ _ _ hp.1)
  | down =>
    exact crossing_in_quadratic_window price onset .down anchor restore budget mrf _ he hp
      (crossingWindowBound_satisfies_quadratic _ _ _ _ hp.1)

/-- 带步长上界条件的有界窗口落核定理：若 `onset` 时刻价格严格位于离开侧核外（`.up` 为 `anchor.hi < price onset`，
`.down` 为 `price onset < anchor.lo`）、存在 `t` 满足 `onset < t ∧ t ≤ bound` 且按 `side` 越沿，
且对所有 `onset ≤ k < bound` 有 `|price (k + 1) - price k| ≤ anchor.hi - anchor.lo`，
则存在 `t'` 满足 `onset < t' ∧ t' ≤ bound` 且价格落入闭核 `[anchor.lo, anchor.hi]`。 -/
theorem core_hit_in_window_of_step_le_width
    (price : InfPath ℚ) (onset bound : ℕ) (side : Dir) (anchor : Bar ℚ)
    (hout : match side with
      | .up => anchor.hi < price onset
      | .down => price onset < anchor.lo)
    (hcross : ∃ t : ℕ, onset < t ∧ t ≤ bound ∧
      match side with
      | .up => price t ≤ anchor.hi
      | .down => anchor.lo ≤ price t)
    (hstep : ∀ k : ℕ, onset ≤ k → k < bound →
      |price (k + 1) - price k| ≤ anchor.hi - anchor.lo) :
    ∃ t' : ℕ, onset < t' ∧ t' ≤ bound ∧
      anchor.lo ≤ price t' ∧ price t' ≤ anchor.hi := by
  rcases hcross with ⟨t, ht1, ht2, hcr⟩
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, t = onset + d + 1 := ⟨t - onset - 1, by omega⟩
  cases side with
  | up =>
    dsimp only at hout hcr
    induction d with
    | zero =>
      have hs := hstep onset le_rfl (by omega)
      have habs := abs_le.mp hs
      exact ⟨onset + 0 + 1, by omega, ht2, by linarith, hcr⟩
    | succ m ih =>
      by_cases hprev : anchor.hi < price (onset + m + 1)
      · have hs := hstep (onset + m + 1) (by omega) (by omega)
        have habs := abs_le.mp hs
        have hidx : onset + m + 1 + 1 = onset + (m + 1) + 1 := by omega
        rw [hidx] at habs
        exact ⟨onset + (m + 1) + 1, by omega, ht2, by linarith, hcr⟩
      · exact ih (by omega) (by omega) (by linarith)
  | down =>
    dsimp only at hout hcr
    induction d with
    | zero =>
      have hs := hstep onset le_rfl (by omega)
      have habs := abs_le.mp hs
      exact ⟨onset + 0 + 1, by omega, ht2, hcr, by linarith⟩
    | succ m ih =>
      by_cases hprev : price (onset + m + 1) < anchor.lo
      · have hs := hstep (onset + m + 1) (by omega) (by omega)
        have habs := abs_le.mp hs
        have hidx : onset + m + 1 + 1 = onset + (m + 1) + 1 := by omega
        rw [hidx] at habs
        exact ⟨onset + (m + 1) + 1, by omega, ht2, hcr, by linarith⟩
      · exact ih (by omega) (by omega) (by linarith)

/-- 带步长上界条件的闭式窗口落核定理：在 `ExhaustionHyp s.residual s.side s.onset budget` 与 `PullbackHyp s.anchor s.restore s.minRestoringForce` 下，
若 `s.onset` 时刻价格严格位于离开侧核外，
且对所有 `s.onset ≤ k < s.onset + 1 + closedWindow s budget` 满足单步步长 `|s.price (k + 1) - s.price k| ≤ s.anchor.hi - s.anchor.lo`，
则存在 `t` 满足 `s.onset < t ∧ t ≤ s.onset + 1 + closedWindow s budget` 且价格落入闭核 `[s.anchor.lo, s.anchor.hi]`。 -/
theorem core_hit_in_closed_window (s : DynamicsInputs) (budget : ℚ)
    (he : ExhaustionHyp s.residual s.side s.onset budget)
    (hp : PullbackHyp s.anchor s.restore s.minRestoringForce)
    (hout : match s.side with
      | .up => s.anchor.hi < s.price s.onset
      | .down => s.price s.onset < s.anchor.lo)
    (hstep : ∀ k : ℕ, s.onset ≤ k → k < s.onset + 1 + closedWindow s budget →
      |s.price (k + 1) - s.price k| ≤ s.anchor.hi - s.anchor.lo) :
    ∃ t : ℕ, s.onset < t ∧ t ≤ s.onset + 1 + closedWindow s budget ∧
      s.anchor.lo ≤ s.price t ∧ s.price t ≤ s.anchor.hi := by
  have hcross := crossing_in_closed_window s budget he hp
  rcases s with ⟨rule, readStage, depth, price, onset, side, anchor, restore, accCap, tb, mrf, lb⟩
  cases side with
  | up =>
    exact core_hit_in_window_of_step_le_width price onset _ .up anchor hout hcross hstep
  | down =>
    exact core_hit_in_window_of_step_le_width price onset _ .down anchor hout hcross hstep

/-! ## 三之二、惯性假设下标准参数 `(12, 26, 9)` 首值播种 MACD 的三条界 -/

private theorem ema_sub_price_diff_kernel (p : EmaParams) (hp : p.seed = .firstValue)
    (price : ℕ → ℚ) (t : ℕ) :
    price t - emaSeq p price t =
      ∑ j ∈ Finset.range t, (1 - p.alpha) ^ (j + 1) * (price (t - j) - price (t - j - 1)) := by
  induction t with
  | zero => simp [emaSeq, EmaParams.init, hp]
  | succ t ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    have hrec : price (t + 1) - emaSeq p price (t + 1) =
        (1 - p.alpha) * (price (t + 1) - price t) + (1 - p.alpha) * (price t - emaSeq p price t) := by
      rw [emaSeq]
      ring
    rw [hrec, ih, Finset.mul_sum]
    have hterm : ∑ k ∈ Finset.range t,
        (1 - p.alpha) * ((1 - p.alpha) ^ (k + 1) * (price (t - k) - price (t - k - 1))) =
        ∑ k ∈ Finset.range t,
        (1 - p.alpha) ^ (k + 1 + 1) * (price (t - k) - price (t - k - 1)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ']
      ring
    rw [hterm]
    ring

private theorem stdMacd_dif_kernel (price : ℕ → ℚ) (t : ℕ) :
    (macdSeq stdMacd price t).dif =
      ∑ j ∈ Finset.range t,
        ((25 / 27 : ℚ) ^ (j + 1) - (11 / 13 : ℚ) ^ (j + 1)) *
          (price (t - j) - price (t - j - 1)) := by
  have h1 : (macdSeq stdMacd price t).dif =
      (price t - emaSeq (EmaParams.ofPeriod stdMacd.slow stdMacd.slowSeed) price t) -
        (price t - emaSeq (EmaParams.ofPeriod stdMacd.fast stdMacd.fastSeed) price t) := by
    rw [macdSeq_dif]
    ring
  rw [h1, ema_sub_price_diff_kernel _ rfl, ema_sub_price_diff_kernel _ rfl]
  have hq26 : 1 - (EmaParams.ofPeriod stdMacd.slow stdMacd.slowSeed).alpha = 25 / 27 := by
    rw [one_sub_ofPeriod_alpha]; unfold stdMacd MacdParams.firstValue emaDecay; norm_num
  have hq12 : 1 - (EmaParams.ofPeriod stdMacd.fast stdMacd.fastSeed).alpha = 11 / 13 := by
    rw [one_sub_ofPeriod_alpha]; unfold stdMacd MacdParams.firstValue emaDecay; norm_num
  rw [hq26, hq12, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem stdMacd_dea_kernel (price : ℕ → ℚ) (t : ℕ) :
    (macdSeq stdMacd price t).dea =
      (1 / 5 : ℚ) * ∑ i ∈ Finset.range t,
        (4 / 5 : ℚ) ^ i * (macdSeq stdMacd price (t - i)).dif := by
  rw [macdSeq_dea, emaSeq_kernel]
  have h0 : (EmaParams.ofPeriod stdMacd.signal stdMacd.sigSeed).init
      (macdSeq stdMacd price 0).dif = 0 := by
    change (macdSeq stdMacd price 0).dif = 0
    rw [stdMacd_dif_kernel]; simp
  have ha9 : (EmaParams.ofPeriod stdMacd.signal stdMacd.sigSeed).alpha = 1 / 5 := by
    rw [ofPeriod_alpha]; unfold stdMacd MacdParams.firstValue; norm_num
  have hq9 : 1 - (EmaParams.ofPeriod stdMacd.signal stdMacd.sigSeed).alpha = 4 / 5 := by
    rw [ha9]; norm_num
  rw [h0, mul_zero, zero_add, hq9, ha9]

private theorem vel_le_of_inertia_top (price : InfPath ℚ) (a : ℚ)
    (hin : InertiaHyp price a) (t : ℕ) (htop : price (t + 1) ≤ price t) :
    ∀ m : ℕ, m ≤ t → price (t + 1 - m) - price (t - m) ≤ (m : ℚ) * a := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [Nat.sub_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have hd2 := abs_le.mp (hin.2 (t - (k + 1)))
    have h1 : t - (k + 1) + 1 = t - k := by omega
    have h2 : t - (k + 1) + 2 = t + 1 - k := by omega
    have h3 : t + 1 - (k + 1) = t - k := by omega
    rw [h1, h2] at hd2
    rw [h3]
    push_cast
    linarith

private theorem sum_pow_succ_closed (r : ℚ) (n : ℕ) :
    (1 - r) * (∑ j ∈ Finset.range n, r ^ (j + 1)) = r * (1 - r ^ n) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private theorem sum_weighted_pow_succ_closed (r : ℚ) (n : ℕ) :
    (1 - r) ^ 2 * (∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℚ) * r ^ (j + 1)) =
      r - ((n + 1 : ℕ) : ℚ) * r ^ (n + 1) + (n : ℚ) * r ^ (n + 2) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    rw [pow_succ r (m + 1), pow_succ r (m + 2)]
    ring

private theorem sum_k_le_seven (n : ℕ) :
    (∑ j ∈ Finset.range n, ((25 / 27 : ℚ) ^ (j + 1) - (11 / 13 : ℚ) ^ (j + 1))) ≤ 7 := by
  rw [Finset.sum_sub_distrib]
  have h26 := sum_pow_succ_closed (25 / 27 : ℚ) n
  have h12 := sum_pow_succ_closed (11 / 13 : ℚ) n
  have hpow : (11 / 13 : ℚ) ^ n ≤ (25 / 27 : ℚ) ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hnn : (0 : ℚ) ≤ (25 / 27 : ℚ) ^ n := by positivity
  linarith

private theorem sum_weighted_k_le_133 (n : ℕ) :
    (∑ j ∈ Finset.range n,
      ((j + 1 : ℕ) : ℚ) * ((25 / 27 : ℚ) ^ (j + 1) - (11 / 13 : ℚ) ^ (j + 1))) ≤ 133 := by
  have hsplit : (∑ j ∈ Finset.range n,
      ((j + 1 : ℕ) : ℚ) * ((25 / 27 : ℚ) ^ (j + 1) - (11 / 13 : ℚ) ^ (j + 1))) =
      (∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℚ) * (25 / 27 : ℚ) ^ (j + 1)) -
      (∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℚ) * (11 / 13 : ℚ) ^ (j + 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsplit]
  have h26 := sum_weighted_pow_succ_closed (25 / 27 : ℚ) n
  have h12 := sum_weighted_pow_succ_closed (11 / 13 : ℚ) n
  have h26_eq : (∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℚ) * (25 / 27 : ℚ) ^ (j + 1)) =
      675 / 4 - (25 / 27 : ℚ) ^ n * (675 / 4 + (25 / 2 : ℚ) * (n : ℚ)) := by
    have hcast : ((n + 1 : ℕ) : ℚ) = (n : ℚ) + 1 := by push_cast; rfl
    have hpow1 : (25 / 27 : ℚ) ^ (n + 1) = (25 / 27 : ℚ) ^ n * (25 / 27) := pow_succ _ _
    have hpow2 : (25 / 27 : ℚ) ^ (n + 2) = (25 / 27 : ℚ) ^ n * (25 / 27) * (25 / 27) := by
      rw [pow_succ, pow_succ]
    rw [hcast, hpow1, hpow2] at h26
    linarith
  have h12_eq : (∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℚ) * (11 / 13 : ℚ) ^ (j + 1)) =
      143 / 4 - (11 / 13 : ℚ) ^ n * (143 / 4 + (11 / 2 : ℚ) * (n : ℚ)) := by
    have hcast : ((n + 1 : ℕ) : ℚ) = (n : ℚ) + 1 := by push_cast; rfl
    have hpow1 : (11 / 13 : ℚ) ^ (n + 1) = (11 / 13 : ℚ) ^ n * (11 / 13) := pow_succ _ _
    have hpow2 : (11 / 13 : ℚ) ^ (n + 2) = (11 / 13 : ℚ) ^ n * (11 / 13) * (11 / 13) := by
      rw [pow_succ, pow_succ]
    rw [hcast, hpow1, hpow2] at h12
    linarith
  rw [h26_eq, h12_eq]
  have hpow : (11 / 13 : ℚ) ^ n ≤ (25 / 27 : ℚ) ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hnn_n : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
  have hnn_p : (0 : ℚ) ≤ (11 / 13 : ℚ) ^ n := by positivity
  have htail : (11 / 13 : ℚ) ^ n * (143 / 4 + (11 / 2 : ℚ) * (n : ℚ)) ≤
      (25 / 27 : ℚ) ^ n * (675 / 4 + (25 / 2 : ℚ) * (n : ℚ)) := by
    nlinarith
  linarith

private theorem sum_q9_le_one (t : ℕ) :
    (1 / 5 : ℚ) * (∑ i ∈ Finset.range t, (4 / 5 : ℚ) ^ i) ≤ 1 := by
  have hclosed : (1 / 5 : ℚ) * (∑ i ∈ Finset.range t, (4 / 5 : ℚ) ^ i) = 1 - (4 / 5 : ℚ) ^ t := by
    induction t with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  rw [hclosed]
  have hnn : (0 : ℚ) ≤ (4 / 5 : ℚ) ^ t := by positivity
  linarith

private theorem sum_weighted_q9_le_four (t : ℕ) :
    (1 / 5 : ℚ) * (∑ i ∈ Finset.range t, (i : ℚ) * (4 / 5 : ℚ) ^ i) ≤ 4 := by
  have hclosed : (1 / 5 : ℚ) * (∑ i ∈ Finset.range t, (i : ℚ) * (4 / 5 : ℚ) ^ i) =
      4 - (4 / 5 : ℚ) ^ t * (4 + (t : ℚ)) := by
    induction t with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      push_cast
      ring
  rw [hclosed]
  have hnn : (0 : ℚ) ≤ (4 / 5 : ℚ) ^ t * (4 + (t : ℚ)) := by positivity
  linarith

private theorem stdMacd_dif_sub_le_of_inertia_top (price : InfPath ℚ) (a : ℚ)
    (hin : InertiaHyp price a) (t : ℕ) (htop : price (t + 1) ≤ price t)
    (i : ℕ) (hi : i ≤ t) :
    (macdSeq stdMacd price (t - i)).dif ≤ a * (7 * (i : ℚ) + 133) := by
  rw [stdMacd_dif_kernel]
  have hstep : ∀ j ∈ Finset.range (t - i),
      ((25 / 27 : ℚ) ^ (j + 1) - (11 / 13 : ℚ) ^ (j + 1)) *
        (price (t - i - j) - price (t - i - j - 1)) ≤
      ((25 / 27 : ℚ) ^ (j + 1) - (11 / 13 : ℚ) ^ (j + 1)) *
        (((i + j + 1 : ℕ) : ℚ) * a) := by
    intro j hj
    have hj' : j < t - i := Finset.mem_range.mp hj
    have hk_nn : (0 : ℚ) ≤ (25 / 27 : ℚ) ^ (j + 1) - (11 / 13 : ℚ) ^ (j + 1) := by
      have hle : (11 / 13 : ℚ) ^ (j + 1) ≤ (25 / 27 : ℚ) ^ (j + 1) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) (j + 1)
      linarith
    have hvel := vel_le_of_inertia_top price a hin t htop (i + j + 1) (by omega)
    have h1 : t + 1 - (i + j + 1) = t - i - j := by omega
    have h2 : t - (i + j + 1) = t - i - j - 1 := by omega
    rw [h1, h2] at hvel
    exact mul_le_mul_of_nonneg_left hvel hk_nn
  have hsum_le := Finset.sum_le_sum hstep
  have hrhs : (∑ j ∈ Finset.range (t - i),
      ((25 / 27 : ℚ) ^ (j + 1) - (11 / 13 : ℚ) ^ (j + 1)) * (((i + j + 1 : ℕ) : ℚ) * a)) =
      a * ((i : ℚ) * (∑ j ∈ Finset.range (t - i),
        ((25 / 27 : ℚ) ^ (j + 1) - (11 / 13 : ℚ) ^ (j + 1))) +
        (∑ j ∈ Finset.range (t - i),
          ((j + 1 : ℕ) : ℚ) * ((25 / 27 : ℚ) ^ (j + 1) - (11 / 13 : ℚ) ^ (j + 1)))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [hrhs] at hsum_le
  have hk7 := sum_k_le_seven (t - i)
  have hk133 := sum_weighted_k_le_133 (t - i)
  have ha_nn : 0 ≤ a := hin.1
  have hi_nn : (0 : ℚ) ≤ (i : ℚ) := Nat.cast_nonneg i
  have hinner : (i : ℚ) * (∑ j ∈ Finset.range (t - i),
        ((25 / 27 : ℚ) ^ (j + 1) - (11 / 13 : ℚ) ^ (j + 1))) +
        (∑ j ∈ Finset.range (t - i),
          ((j + 1 : ℕ) : ℚ) * ((25 / 27 : ℚ) ^ (j + 1) - (11 / 13 : ℚ) ^ (j + 1))) ≤
      7 * (i : ℚ) + 133 := by
    nlinarith
  exact le_trans hsum_le (mul_le_mul_of_nonneg_left hinner ha_nn)

/-- 惯性假设下标准参数 `stdMacd`（`MacdParams.firstValue 12 26 9`，
三线首值播种）在 `price (t + 1) ≤ price t` 处的 DIF 与 DEA 上界：设 `InertiaHyp price a`（`a` 为 `InertiaHyp` 的二阶差分上界 `cap`）且 `price (t + 1) ≤ price t`，
则 `(macdSeq stdMacd price t).dif ≤ 133 * a` 且 `(macdSeq stdMacd price t).dea ≤ 161 * a`。
本定理仅针对固定参数 `stdMacd`，不针对任意 MACD 参数。 -/
theorem macd_dif_dea_le_at_top_of_inertia (price : InfPath ℚ) (a : ℚ)
    (hin : InertiaHyp price a) (t : ℕ) (htop : price (t + 1) ≤ price t) :
    (macdSeq stdMacd price t).dif ≤ 133 * a ∧ (macdSeq stdMacd price t).dea ≤ 161 * a := by
  constructor
  · have h0 := stdMacd_dif_sub_le_of_inertia_top price a hin t htop 0 (Nat.zero_le t)
    simp only [Nat.sub_zero, Nat.cast_zero, mul_zero, zero_add] at h0
    linarith
  · rw [stdMacd_dea_kernel]
    have hstep : ∀ i ∈ Finset.range t,
        (4 / 5 : ℚ) ^ i * (macdSeq stdMacd price (t - i)).dif ≤
        (4 / 5 : ℚ) ^ i * (a * (7 * (i : ℚ) + 133)) := by
      intro i hi
      have hi' : i < t := Finset.mem_range.mp hi
      exact mul_le_mul_of_nonneg_left
        (stdMacd_dif_sub_le_of_inertia_top price a hin t htop i (le_of_lt hi'))
        (by positivity)
    have hsum_le := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep) (by norm_num : (0 : ℚ) ≤ 1 / 5)
    have hrhs : (1 / 5 : ℚ) * (∑ i ∈ Finset.range t, (4 / 5 : ℚ) ^ i * (a * (7 * (i : ℚ) + 133))) =
        a * (7 * ((1 / 5 : ℚ) * ∑ i ∈ Finset.range t, (i : ℚ) * (4 / 5 : ℚ) ^ i) +
          133 * ((1 / 5 : ℚ) * ∑ i ∈ Finset.range t, (4 / 5 : ℚ) ^ i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hrhs] at hsum_le
    have hq9_1 := sum_q9_le_one t
    have hq9_4 := sum_weighted_q9_le_four t
    have ha_nn : 0 ≤ a := hin.1
    nlinarith

/-- 惯性假设下标准参数 `stdMacd`（`MacdParams.firstValue 12 26 9`，
三线首值播种）的续涨界：设 `InertiaHyp price a`（`a` 为 `InertiaHyp` 的 `cap`），
若时刻 `t` 满足 `161 * a < (macdSeq stdMacd price t).dea`，则必有 `price t < price (t + 1)`。
本定理仅针对固定参数 `stdMacd`。 -/
theorem price_rises_of_dea_gt_of_inertia (price : InfPath ℚ) (a : ℚ)
    (hin : InertiaHyp price a) (t : ℕ) (hdea : 161 * a < (macdSeq stdMacd price t).dea) :
    price t < price (t + 1) := by
  by_contra h
  have hle := (macd_dif_dea_le_at_top_of_inertia price a hin t (not_lt.mp h)).2
  linarith

/-- 惯性假设下标准参数 `stdMacd`（`MacdParams.firstValue 12 26 9`，
三线首值播种）的负柱存在界：设 `InertiaHyp price a`（`a` 为 `InertiaHyp` 的 `cap`），若 `s ≤ t`、
时刻 `t` 满足 `price (t + 1) ≤ price t` 且时刻 `s` 满足 `161 * a < (macdSeq stdMacd price s).dea`，
则存在 `u` 满足 `s < u ∧ u ≤ t`（含 `u = t`）且 `(macdSeq stdMacd price u).hist < 0`。
本定理仅针对固定参数 `stdMacd`。 -/
theorem green_bar_before_top_of_dea_gt_of_inertia (price : InfPath ℚ) (a : ℚ)
    (hin : InertiaHyp price a) (s t : ℕ) (hst : s ≤ t) (htop : price (t + 1) ≤ price t)
    (hpeak : 161 * a < (macdSeq stdMacd price s).dea) :
    ∃ u : ℕ, s < u ∧ u ≤ t ∧ (macdSeq stdMacd price u).hist < 0 := by
  have ht_le := (macd_dif_dea_le_at_top_of_inertia price a hin t htop).2
  by_contra! hall
  have hmono : ∀ k : ℕ, s + k ≤ t →
      (macdSeq stdMacd price s).dea ≤ (macdSeq stdMacd price (s + k)).dea := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hnonneg : 0 ≤ (macdSeq stdMacd price (s + m + 1)).hist :=
        hall (s + m + 1) (by omega) (by omega)
      have hstep : (macdSeq stdMacd price (s + m)).dea ≤
          (macdSeq stdMacd price (s + m + 1)).dea := by
        by_contra hlt
        have hlt' : (macdSeq stdMacd price (s + m + 1)).dea <
            (macdSeq stdMacd price (s + m)).dea := lt_of_not_ge hlt
        have hneg := (macdSeq_hist_neg_iff stdMacd price (s + m) (by decide)).mpr hlt'
        linarith
      have hidx : s + (m + 1) = s + m + 1 := by omega
      rw [hidx]
      linarith
  have hst_dea := hmono (t - s) (by omega)
  have heq : s + (t - s) = t := by omega
  rw [heq] at hst_dea
  linarith

/-! ## 四、对抗延拓定理 -/

/-- 任意有限前缀的对抗延拓定理：对任意长度 `onset + 1` 的有限前缀 `h`、任意锚定区间 `anchor`
与方向 `side`，存在无限延拓路径 `x` 与加速度上界 `cap`，使 `prefixOf x (onset + 1) = h`、
`InertiaHyp x cap` 成立，且对一切严格晚于 `onset` 的时刻 `t`，价格始终严格位于离开侧核沿之外。 -/
theorem adversarial_extension_avoids_crossing
    (h : History ℚ) (onset : ℕ) (hlen : h.length = onset + 1)
    (anchor : Bar ℚ) (side : Dir) :
    ∃ (x : InfPath ℚ) (cap : ℚ),
      prefixOf x (onset + 1) = h ∧
      InertiaHyp x cap ∧
      ∀ t : ℕ, onset < t →
        match side with
        | .up => anchor.hi < x t
        | .down => x t < anchor.lo := by
  let extVal : ℚ := match side with | .up => anchor.hi + 1 | .down => anchor.lo - 1
  let x : InfPath ℚ := fun t => h[t]?.getD extVal
  let cap : ℚ := (Finset.range (onset + 1)).sum
    (fun t => |(x (t + 2) - x (t + 1)) - (x (t + 1) - x t)|)
  have hcap_nn : 0 ≤ cap := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have htail : ∀ t : ℕ, onset < t → x t = extVal := by
    intro t ht
    simp only [x, List.getElem?_eq_none (by omega : h.length ≤ t), Option.getD_none]
  refine ⟨x, cap, ?_, ⟨hcap_nn, ?_⟩, ?_⟩
  · apply List.ext_getElem (by simp [prefixOf, hlen])
    intro i hi1 hi2
    simp only [prefixOf, List.getElem_ofFn, x, List.getElem?_eq_getElem hi2, Option.getD_some]
  · intro t
    by_cases ht : t < onset + 1
    · exact Finset.single_le_sum
        (f := fun k => |(x (k + 2) - x (k + 1)) - (x (k + 1) - x k)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr ht)
    · rw [htail (t + 2) (by omega), htail (t + 1) (by omega), htail t (by omega)]
      simpa using hcap_nn
  · intro t ht
    rw [htail t ht]
    cases side <;> dsimp only [extVal] <;> linarith

/-- 在线前提下的对抗延拓否证定理：给定 `s : DynamicsInputs` 与背驰判据 `divNow`，
若在当前前缀 `prefixOf s.price (s.onset + 1)` 上 `divNow` 与最近枢配准同时成立，
则存在共享同一前缀的价格路径 `x` 与惯性界 `cap`，使替换价格与惯性上界后的输入
满足 `InertiaHyp x cap` 且违反 `DivReturnsToCenterHyp`。 -/
theorem adversarial_extension_refutes_divReturnsToCenterHyp
    (s : DynamicsInputs) (divNow : History ℚ → Decomposition ℚ → Dir → Prop)
    (hdiv : divNow (prefixOf s.price (s.onset + 1))
      (s.readStage s.depth (prefixOf s.price (s.onset + 1))).val s.side)
    (hreg : ∃ z, (s.readStage s.depth (prefixOf s.price (s.onset + 1))).val.recent 0
      (s.readStage s.depth (prefixOf s.price (s.onset + 1))).val.steps.length = some z ∧
      z.core = s.anchor) :
    ∃ (x : InfPath ℚ) (cap : ℚ),
      prefixOf x (s.onset + 1) = prefixOf s.price (s.onset + 1) ∧
      InertiaHyp x cap ∧
      ¬ DivReturnsToCenterHyp { s with price := x, accelerationCap := cap } divNow := by
  obtain ⟨x, cap, hpre, hiner, havoid⟩ :=
    adversarial_extension_avoids_crossing (prefixOf s.price (s.onset + 1)) s.onset
      (by simp [prefixOf]) s.anchor s.side
  refine ⟨x, cap, hpre, hiner, ?_⟩
  intro hret
  unfold DivReturnsToCenterHyp at hret
  dsimp only at hret
  rw [hpre] at hret
  obtain ⟨t, ht, hcr⟩ := hret hdiv hreg
  have ha := havoid t ht
  cases hsd : s.side with
  | up =>
    simp only [hsd] at ha hcr
    linarith
  | down =>
    simp only [hsd] at ha hcr
    linarith

/-- 固定惯性帽下的对抗延拓定理：设 `0 ≤ cap` 与 `1 ≤ onset`，若路径 `x0` 对所有 `t + 2 ≤ onset` 满足二阶差分绝对值不超过 `cap`，
且在 `onset` 时刻严格位于离开侧核外、末步速度 `x0 onset - x0 (onset - 1)` 不朝核内（`.up` 时非负，`.down` 时非正），
则存在共享前缀 `prefixOf x0 (onset + 1)` 的无限路径 `x` 满足 `InertiaHyp x cap`，
且对一切 `onset < t` 始终严格位于离开侧核沿之外（既不越过也不触及）。 -/
theorem adversarial_extension_fixed_inertia
    (x0 : InfPath ℚ) (onset : ℕ) (honset : 1 ≤ onset)
    (anchor : Bar ℚ) (side : Dir) (cap : ℚ) (hcap : 0 ≤ cap)
    (hpre : ∀ t : ℕ, t + 2 ≤ onset →
      |(x0 (t + 2) - x0 (t + 1)) - (x0 (t + 1) - x0 t)| ≤ cap)
    (hout : match side with
      | .up => anchor.hi < x0 onset ∧ 0 ≤ x0 onset - x0 (onset - 1)
      | .down => x0 onset < anchor.lo ∧ x0 onset - x0 (onset - 1) ≤ 0) :
    ∃ x : InfPath ℚ,
      prefixOf x (onset + 1) = prefixOf x0 (onset + 1) ∧
      InertiaHyp x cap ∧
      ∀ t : ℕ, onset < t →
        match side with
        | .up => anchor.hi < x t
        | .down => x t < anchor.lo := by
  let v : ℚ := x0 onset - x0 (onset - 1)
  let x : InfPath ℚ := fun t =>
    if t ≤ onset then x0 t else x0 onset + ((t - onset : ℕ) : ℚ) * v
  have hx_ge : ∀ k : ℕ, onset ≤ k → x k = x0 onset + ((k - onset : ℕ) : ℚ) * v := by
    intro k hk
    by_cases hle : k ≤ onset
    · have heq : k = onset := by omega
      subst heq
      simp [x]
    · simp [x, hle]
  refine ⟨x, ?_, ⟨hcap, ?_⟩, ?_⟩
  · apply List.ext_getElem (by simp [prefixOf])
    intro i hi1 _
    have hi : i ≤ onset := by simp only [prefixOf, List.length_ofFn] at hi1; omega
    simp only [prefixOf, List.getElem_ofFn, x, hi, ↓reduceIte]
  · intro t
    by_cases h1 : t + 2 ≤ onset
    · simp only [x, h1, show t + 1 ≤ onset by omega, show t ≤ onset by omega, ↓reduceIte]
      exact hpre t h1
    · by_cases h2 : t + 1 = onset
      · have ht0 : t = onset - 1 := by omega
        have hx0 : x t = x0 (onset - 1) := by simp [x, ht0]
        have hx1 : x (t + 1) = x0 onset := by simp [x, h2]
        have hx2 : x (t + 2) = x0 onset + v := by
          rw [hx_ge (t + 2) (by omega)]
          have hsub : t + 2 - onset = 1 := by omega
          rw [hsub]
          simp
        rw [hx0, hx1, hx2]
        have hzero : (x0 onset + v - x0 onset) - (x0 onset - x0 (onset - 1)) = 0 := by
          dsimp only [v]; ring
        rw [hzero, abs_zero]
        exact hcap
      · have hge : onset ≤ t := by omega
        rw [hx_ge (t + 2) (by omega), hx_ge (t + 1) (by omega), hx_ge t hge]
        have hs1 : t + 1 - onset = (t - onset) + 1 := by omega
        have hs2 : t + 2 - onset = (t - onset) + 2 := by omega
        rw [hs1, hs2]
        have hzero : (x0 onset + (((t - onset) + 2 : ℕ) : ℚ) * v -
            (x0 onset + (((t - onset) + 1 : ℕ) : ℚ) * v)) -
            (x0 onset + (((t - onset) + 1 : ℕ) : ℚ) * v -
            (x0 onset + ((t - onset : ℕ) : ℚ) * v)) = 0 := by
          push_cast; ring
        rw [hzero, abs_zero]
        exact hcap
  · intro t ht
    rw [hx_ge t (by omega)]
    have hnn : (0 : ℚ) ≤ ((t - onset : ℕ) : ℚ) := Nat.cast_nonneg _
    cases side with
    | up =>
      dsimp only at hout ⊢
      have hv : 0 ≤ v := hout.2
      nlinarith [hout.1]
    | down =>
      dsimp only at hout ⊢
      have hv : v ≤ 0 := hout.2
      nlinarith [hout.1]

end Chan.Proofs.HypothesesBasics
