module

public import Chan.Hypotheses.Dynamics
public import Chan.Proxy.Macd
public import Mathlib.Data.Rat.Floor

/-!
# M19a 命名假设与条件定理陈述草稿（FM-51，#2730）

本模块为票 #2730（FM-51，M19a 命名假设与条件定理）拟新增的一般性陈述草稿，
所有定理当前均为待证目标（`sorry`），待非作者反例先行审核后再冻结并进入证明阶段。
主干已有同题定理（如 `Chan.Proofs.DynamicsCrossing` 中的存在性越沿定理，
以及 `Chan.Proofs.DivergenceCloseout`、`Chan.Proofs.LivenessBasics` 中的弱安全性定理）
不在本文件重写。

内容分为四组：
1. 第 30 课两前提在轨迹层没有内容（`EfficientPriceMarket` 与 `NonIdenticalTrading`）；
2. 门禁 14 所需的正仿射等变引理（覆盖 `Chan/Hypotheses/Dynamics.lean` 全部九个命名假设）
   以及 `halfPeakArea` 的缩放与对称求和引理；
3. 衰竭加一致正回复下的显式二次时间上界越沿定理，以及附加步长不超过核宽条件后的闭核返回定理；
4. 有限前缀上的对抗延拓定理（含固定惯性帽版本）。
-/

@[expose] public section

namespace Chan.Proofs.HypothesesBasics

open Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Limits Chan.Defs.Order Chan.Defs.Path Chan.Defs.Signal
open Chan.Hypotheses Chan.Proxy

/-! ## 辅助定义 -/

/-- 正仿射换价 `p ↦ a * p + b`（`0 < a`）作用在闭区间 `Chan.Defs.Order.Bar ℚ` 上。 -/
def mapBarAffine (a b : ℚ) (ha : 0 < a) (z : Bar ℚ) : Bar ℚ :=
  ⟨a * z.lo + b, a * z.hi + b,
    add_le_add (mul_le_mul_of_nonneg_left z.ordered ha.le) le_rfl⟩

/-- 正仿射换价 `p ↦ a * p + b` 下的回复场共变变换：`p ↦ a * restore ((p - b) / a)`。 -/
def mapRestoreAffine (a b : ℚ) (restore : ℚ → ℚ) (p : ℚ) : ℚ :=
  a * restore ((p - b) / a)

/-- 正仿射换价 `p ↦ a * p + b` 作用在单笔成交事件 `Chan.Hypotheses.OrderEvent` 上，
保持参与者、买卖方向与成交数量不变，仅变换成交价。 -/
def mapOrderAffine (a b : ℚ) (e : OrderEvent) : OrderEvent :=
  { e with price := a * e.price + b }

/-- 正仿射换价 `p ↦ a * p + b` 作用在带标签市场 `Chan.Hypotheses.TaggedMarket` 上，
保持参与者集合不变，逐笔变换成交价并同步变换开盘价。 -/
def mapMarketAffine (a b : ℚ) (m : TaggedMarket) : TaggedMarket where
  participants := m.participants
  tape := fun t => (m.tape t).map (mapOrderAffine a b)
  registered := by
    intro t e he
    rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩
    exact m.registered t e₀ he₀
  openingPrice := a * m.openingPrice + b

/-- 与具体价格轨迹无关的统一估值口径：取当前前缀末时刻的最后一笔成交价，缺省取 `0`。 -/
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

/-! ## 一、第 30 课两前提在轨迹层没有内容（待证清单第 2 项） -/

/-- 对任意价格轨迹 `x : InfPath ℚ`，存在带标签市场 `m` 使其成交价投影等于 `x`，
且同时满足统一估值口径 `lastTradeValue` 下的 `EfficientPriceMarket` 与 `NonIdenticalTrading`。 -/
theorem exists_efficient_nonIdentical_market_for_path (x : InfPath ℚ) :
    ∃ m : TaggedMarket,
      tradePrice m = x ∧
      EfficientPriceMarket m lastTradeValue ∧
      NonIdenticalTrading m := by
  sorry

/-- 【核验工位替换第 2 条，FM-51 反例先行】对任意价格轨迹 `x : InfPath ℚ`，存在只有一名参与者的
带标签市场 `m`，其成交价投影等于 `x`，在统一估值口径 `lastTradeValue` 下满足 `EfficientPriceMarket`，
而不满足 `NonIdenticalTrading`（完全趋同：一人自我交易）。对应 [072:32]「就算一个庄家自己全买了，
一个人天天自我交易，也永远逃不出形态学画的圈圈」：两前提不成立时同样不约束轨迹。 -/
theorem exists_efficient_identical_market_for_path (x : InfPath ℚ) :
    ∃ m : TaggedMarket,
      tradePrice m = x ∧
      EfficientPriceMarket m lastTradeValue ∧
      ¬ NonIdenticalTrading m := by
  sorry

/-- 【核验工位建议追加】带自由估值参数的 `EfficientPriceMarket` 在市场层恒可满足：
对任意带标签市场 `m`，存在估值函数 `value` 使 `EfficientPriceMarket m value`。
这条把「估值参数任取时价格有效性没有内容」写成显式陈述。 -/
theorem efficientPriceMarket_exists_value (m : TaggedMarket) :
    ∃ value : List (List OrderEvent) → ℚ, EfficientPriceMarket m value := by
  sorry

/-! ## 二、门禁 14 正仿射等变引理与 `halfPeakArea` 性质（待证清单第 7 项） -/

/-- `LivenessHyp` 的正仿射等变引理：当 `0 < a` 且两个读层器在对应换价前缀上的段表保持相同的
`(s.source, s.dir)` 投影集合时，换价路径满足 `LivenessHyp` 当且仅当原路径满足 `LivenessHyp`。 -/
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
  sorry

/-- `InertiaHyp` 的正仿射等变引理：当 `0 < a` 时，换价路径 `t ↦ a * x t + b`
在缩放上界 `a * cap` 下满足 `InertiaHyp`，当且仅当原路径 `x` 在 `cap` 下满足 `InertiaHyp`。 -/
theorem inertiaHyp_posAffine_iff (x : InfPath ℚ) (cap a b : ℚ) (ha : 0 < a) :
    InertiaHyp (fun t => a * x t + b) (a * cap) ↔ InertiaHyp x cap := by
  sorry

/-- `ExhaustionHyp` 的正比例缩放等变引理：当 `0 < a` 时，缩放推力 `t ↦ a * thrust t`
在缩放预算 `a * budget` 下满足 `ExhaustionHyp`，当且仅当原推力在 `budget` 下满足 `ExhaustionHyp`。 -/
theorem exhaustionHyp_posScale_iff (thrust : InfPath ℚ) (side : Dir) (onset : ℕ)
    (budget a : ℚ) (ha : 0 < a) :
    ExhaustionHyp (fun t => a * thrust t) side onset (a * budget) ↔
      ExhaustionHyp thrust side onset budget := by
  sorry

/-- 残余推力版 `ExhaustionHyp` 的正仿射等变引理：当 `0 < a` 时，将价格作 `p ↦ a * p + b`
且回复场作共变变换 `mapRestoreAffine a b restore`，所得残余推力在 `a * budget` 下满足
`ExhaustionHyp` 当且仅当原残余推力在 `budget` 下满足 `ExhaustionHyp`。 -/
theorem exhaustionHyp_residual_posAffine_iff (price : InfPath ℚ) (restore : ℚ → ℚ)
    (side : Dir) (onset : ℕ) (budget a b : ℚ) (ha : 0 < a) :
    ExhaustionHyp (crossingResidual (fun t => a * price t + b) (mapRestoreAffine a b restore))
        side onset (a * budget) ↔
      ExhaustionHyp (crossingResidual price restore) side onset budget := by
  sorry

/-- `PullbackHyp` 的正仿射等变引理：当 `0 < a` 时，换价区间 `mapBarAffine a b ha zone`、
共变回复场 `mapRestoreAffine a b restore` 与缩放强度 `a * strength` 满足 `PullbackHyp`，
当且仅当原三元组满足 `PullbackHyp`。 -/
theorem pullbackHyp_posAffine_iff (zone : Bar ℚ) (restore : ℚ → ℚ) (strength a b : ℚ) (ha : 0 < a) :
    PullbackHyp (mapBarAffine a b ha zone) (mapRestoreAffine a b restore) (a * strength) ↔
      PullbackHyp zone restore strength := by
  sorry

/-- `LinearPullbackHyp` 的正仿射等变引理：当 `0 < a` 时，在换价区间与共变回复场下，
无量纲劲度系数 `κ` 不变、误差项缩放为 `a * slack`，所得 `LinearPullbackHyp` 与原式等价。 -/
theorem linearPullbackHyp_posAffine_iff (zone : Bar ℚ) (restore : ℚ → ℚ)
    (κ slack a b : ℚ) (ha : 0 < a) :
    LinearPullbackHyp (mapBarAffine a b ha zone) (mapRestoreAffine a b restore) κ (a * slack) ↔
      LinearPullbackHyp zone restore κ slack := by
  sorry

/-- `SymUnimodalBarGroupHyp` 的正比例缩放等变引理：柱高为差值非负量，当 `0 < a` 时，
按 `a` 正比例缩放各柱高保持 `SymUnimodalBarGroupHyp` 等价。 -/
theorem symUnimodalBarGroupHyp_posScale_iff (heights : List ℚ) (a : ℚ) (ha : 0 < a) :
    SymUnimodalBarGroupHyp (heights.map (a * ·)) ↔ SymUnimodalBarGroupHyp heights := by
  sorry

/-- `halfPeakArea` 的齐次缩放引理：对任意有理缩放因子 `a`，缩放后柱列的半组面积等于 `a` 乘原半组面积。 -/
theorem halfPeakArea_scale (heights : List ℚ) (a : ℚ) :
    halfPeakArea (heights.map (a * ·)) = a * halfPeakArea heights := by
  sorry

/-- 对称柱列的两倍半组面积恒等式：只要 `heights = heights.reverse`（不要求非空、非负或单峰），
整列之和等于 `2 * halfPeakArea heights`。 -/
theorem sum_eq_two_mul_halfPeakArea_of_reverse (heights : List ℚ) (hsym : heights = heights.reverse) :
    heights.sum = 2 * halfPeakArea heights := by
  sorry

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
  sorry

/-- `tradePrice` 的仿射等变引理：对任意 `a b : ℚ` 与市场 `m`，变换后市场的逐时刻成交价
等于 `a * tradePrice m t + b`。 -/
theorem tradePrice_mapMarketAffine (m : TaggedMarket) (a b : ℚ) (t : ℕ) :
    tradePrice (mapMarketAffine a b m) t = a * tradePrice m t + b := by
  sorry

/-- `EfficientPriceMarket` 的正仿射等变引理：当 `0 < a` 且估值函数 `value'` 在换价成交带前缀上
满足 `value' (prefixOf (mapMarketAffine a b m).tape (t + 1)) = a * value (prefixOf m.tape (t + 1)) + b` 时，
换价市场对 `value'` 满足 `EfficientPriceMarket` 当且仅当原市场对 `value` 满足 `EfficientPriceMarket`。 -/
theorem efficientPriceMarket_posAffine_iff (m : TaggedMarket)
    (value value' : List (List OrderEvent) → ℚ) (a b : ℚ) (ha : 0 < a)
    (hval : ∀ t, value' (prefixOf (mapMarketAffine a b m).tape (t + 1)) =
      a * value (prefixOf m.tape (t + 1)) + b) :
    EfficientPriceMarket (mapMarketAffine a b m) value' ↔
      EfficientPriceMarket m value := by
  sorry

/-- `NonIdenticalTrading` 的仿射不变引理：该谓词仅依赖参与者与买卖方向，对任意 `a b : ℚ`，
换价市场 `mapMarketAffine a b m` 满足 `NonIdenticalTrading` 当且仅当 `m` 满足 `NonIdenticalTrading`。 -/
theorem nonIdenticalTrading_mapMarketAffine_iff (m : TaggedMarket) (a b : ℚ) :
    NonIdenticalTrading (mapMarketAffine a b m) ↔ NonIdenticalTrading m := by
  sorry

/-! ## 三、有时间上界的窗口内越沿与带步长界的闭核返回（待证清单第 6 项） -/

/-- 显式二次截止时刻越沿定理（对应 #2322 裁定第 7.2 节的二次不等式界）：
在 `ExhaustionHyp`（预算 `budget`）与 `PullbackHyp`（下界 `strength`）下，
若自然数 `M` 满足二次不等式
`dist0 + M * (vel0 + budget) - strength * (M * (M + 1)) / 2 ≤ 0`，
则存在时刻 `t` 满足 `onset < t ∧ t ≤ onset + 1 + M` 且按 `side` 越过或触及离开侧核沿。
结论是越过或触及离开侧核沿，不要求落入闭核。 -/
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
  sorry

/-- 闭式窗口上界 `crossingWindowBound` 满足二次截止不等式：
只要 `0 < strength`，令 `M := crossingWindowBound dist0 vel0 budget strength`，
则 `dist0 + M * (vel0 + budget) - strength * (M * (M + 1)) / 2 ≤ 0`。 -/
theorem crossingWindowBound_satisfies_quadratic (dist0 vel0 budget strength : ℚ)
    (hs : 0 < strength) :
    let M := crossingWindowBound dist0 vel0 budget strength
    dist0 + (M : ℚ) * (vel0 + budget) - strength * ((M * (M + 1) : ℕ) : ℚ) / 2 ≤ 0 := by
  sorry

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
  sorry

/-- 附加步长不超过核宽条件后的有界窗口落核定理：
若 `onset` 时刻价格严格位于离开侧核外、在窗口 `(onset, bound]` 内存在某时刻按 `side` 越沿，
且该窗口内每步价格变化绝对值不超过核宽 `anchor.hi - anchor.lo`，
则在同一个有界窗口 `(onset, bound]` 内必存在时刻 `t'` 使价格落入闭核 `[anchor.lo, anchor.hi]`。 -/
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
  sorry

/-- 【核验工位建议追加】`crossing_in_closed_window` 的显式窗口长度。 -/
def closedWindow (s : DynamicsInputs) (budget : ℚ) : ℕ :=
  crossingWindowBound
    (directedEdgeDist s.price s.onset s.side s.anchor)
    (directedOnsetVel s.price s.onset s.side)
    budget s.minRestoringForce

/-- 【核验工位建议追加】衰竭加回复推出在有时间上界的窗口内落入闭核（第 6 项落核式）：
在 `ExhaustionHyp` 与 `PullbackHyp` 下，若离开时刻严格位于离开侧核外、且窗口
`[s.onset, s.onset + 1 + closedWindow s budget)` 内每步价格变化绝对值不超过核宽，
则在同一窗口 `(s.onset, s.onset + 1 + closedWindow s budget]` 内存在落入闭核的时刻。
去掉步长前提的反例为 `wit_hypotheses_cross_without_core_hit`。 -/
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
  sorry

/-! ## 三之二、惯性下的三条界（待证清单第 3 项，核验工位补写） -/

/-- 标准参数 `(12, 26, 9)`、三线首值播种的 MACD 参数。 -/
def stdMacd : MacdParams := MacdParams.firstValue 12 26 9 (by decide)

/-- 【核验工位补写，第 3 项第一条】惯性下见顶那根的 DIF 与 DEA 上界：
若价格路径满足惯性假设 `InertiaHyp price a`（二阶差分绝对值不超过 `a`），且下标 `t` 是见顶那根
（下一根不高于它：`price (t + 1) ≤ price t`），则标准 `(12, 26, 9)` 首值播种的 `macdSeq` 在 `t` 处
`dif ≤ 133 * a` 且 `dea ≤ 161 * a`。常数为上确界：`133 = Σ_{j≥0} (j+1) k_j`，
`161 = 133 + (4/5)/(1/5) · Σ_{j≥0} k_j`，`k_j = (25/27)^(j+1) - (11/13)^(j+1)`；
对每个有限 `t` 可达逐 `t` 的部分和，跨 `t` 不可达。 -/
theorem macd_dif_dea_le_at_top_of_inertia (price : InfPath ℚ) (a : ℚ)
    (hin : InertiaHyp price a) (t : ℕ) (htop : price (t + 1) ≤ price t) :
    (macdSeq stdMacd price t).dif ≤ 133 * a ∧ (macdSeq stdMacd price t).dea ≤ 161 * a := by
  sorry

/-- 【核验工位补写，第 3 项第二条】惯性下 DEA 高于 `161 * a` 时下一根必续涨。 -/
theorem price_rises_of_dea_gt_of_inertia (price : InfPath ℚ) (a : ℚ)
    (hin : InertiaHyp price a) (t : ℕ) (hdea : 161 * a < (macdSeq stdMacd price t).dea) :
    price t < price (t + 1) := by
  sorry

/-- 【核验工位补写，第 3 项第三条】惯性下 DEA 峰值超过 `161 * a` 则见顶前柱子必先翻绿：
若 `s ≤ t`、`t` 是见顶那根、且 `s` 处 DEA 高于 `161 * a`，则存在 `u` 满足 `s < u ≤ t`
且 `u` 处柱高 `hist < 0`。 -/
theorem green_bar_before_top_of_dea_gt_of_inertia (price : InfPath ℚ) (a : ℚ)
    (hin : InertiaHyp price a) (s t : ℕ) (hst : s ≤ t) (htop : price (t + 1) ≤ price t)
    (hpeak : 161 * a < (macdSeq stdMacd price s).dea) :
    ∃ u : ℕ, s < u ∧ u ≤ t ∧ (macdSeq stdMacd price u).hist < 0 := by
  sorry

/-! ## 四、对抗延拓定理（待证清单第 6 项） -/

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
  sorry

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
  sorry

/-- 固定惯性帽下的对抗延拓定理：设 `0 ≤ cap` 与 `1 ≤ onset`，若已有路径 `x0` 在前缀内
二阶差分绝对值不超过 `cap`，且在 `onset` 时刻已严格位于离开侧核外且末步速度不朝核内，
则存在共享前缀 `prefixOf x0 (onset + 1)` 的无限路径 `x` 满足 `InertiaHyp x cap`
且对一切 `t > onset` 永不越过离开侧核沿。 -/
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
  sorry

end Chan.Proofs.HypothesesBasics
