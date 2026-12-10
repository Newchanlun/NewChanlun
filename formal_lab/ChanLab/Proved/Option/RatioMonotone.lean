module

public import ChanLab.Proved.Option.RatioStructIso
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# 期权比价 K 线取法、派生比价退化、隐含波动率独立自由度与日历比价（#2634 猜想第三批癸）

本模块基于缠论原文（`009:30`、`072:22`、`073:48`、`073:52`）对「比价关系构成独立买卖系统」的要求，
在任意有序域 `F`（例如 `ℚ`、`ℝ`，包含有理数参数的美式 CRR 二叉树实例）上以模型无关前提证明：

1. **Q1（从原文 `009:30` 出发构造比价 K 线的三种取法比较，取法为本任务选择）**：
   - 取法 (a)：端点相除 `A.high / B.high`、`A.low / B.low`；
   - 取法 (b)：盘中同步价格的真实最高 `max (A_i / B_i)` 与最低 `min (A_i / B_i)`；
   - 取法 (c)：只用收盘比价连成的折线。
   证明：盘中看涨与正股同向单调联动（`Δ ≥ 0` 且 `Ω ≥ 1`）时，取法 (a) 精确等于取法 (b)，且 `Ω > 1` 时与正股结构同构；
   盘中看跌与正股反向联动（`P > 0` 且 `Δ_P ≤ 0`）时，真实最高为 `P.high / S.low`、真实最低为 `P.low / S.high`，
   只要 `S.low < S.high`，取法 (a) 严格低估真实最高且严格高估真实最低。
2. **Q2（派生比价退化与结构差异的唯一来源，含原 P1 与原 P5）**：
   - 精确差分恒等式：`C(S₂)/S₂ - C(S₁)/S₁ = ((S₂ - S₁) * C(S₁) / (S₁ * S₂)) * (Ω(S₁, S₂) - 1)`；
   - 同一 `(τ, σ)` 下，看涨比价（`Ω > 1`）与正股 `StructIso` / `TowerStructIso`，
     看跌比价（`P > 0, Δ_P ≤ 0`）与正股 `StructDualIso` / `TowerStructDualIso`，不构成独立于正股技术面的系统；
   - 跨时间/变隐波充分条件：每对端点正股价差乘最小比价斜率 `m_S` 大于时间变化率上界乘时间差加隐波变化率上界乘隐波差，
     则跨时间比价与正股结构同构；
   - 逆否主定理：比价图与正股图之间的一切结构差异，只能来自时间损耗（`τ` 变化）与隐含波动率变化（`σ` 变化）
     击穿正股价差门槛。
3. **Q3（类比命题：隐含波动率作为相对估值自由度的单调一一对应与独立性）**：
   - 同一 `(S, K, τ)` 下严格正差分 Vega 蕴含定价关于隐含波动率严格单调递增，并在值域上存在唯一严格单调逆映射（一一对应）；
   - 正股段列与隐含波动率段列可任意独立取值并保持定价与反演一致，不存在由正股结构决定隐波结构的函数。
4. **Q5（期权对期权的日历比价）**：
   - 精确差分恒等式：`C₁(S₂)/C₂(S₂) - C₁(S₁)/C₂(S₁) = ((S₂ - S₁) * C₁(S₁) / (S₁ * C₂(S₂))) * (Ω₁ - Ω₂)`；
   - 同期限结构且 `Ω₁ > Ω₂` 时退化为与正股同构；同一正股价下随近远月隐波/期限结构单调独立变动。
-/

namespace ChanLab.Option.Ratio

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws
open ChanLab.Tower ChanLab.Signal

universe u

@[expose] public section

/-! ## 一、正半轴价格域与差分有效杠杆 -/

/-- 有序域的正半轴 `{ x : F // 0 < x }`，用于表示严格正的正股价、期权价或隐含波动率。 -/
abbrev Pos (F : Type u) [Zero F] [LT F] := { x : F // (0 : F) < x }

/-- 割线差分 `Δ(S₁, S₂) = (V(S₂) - V(S₁)) / (S₂ - S₁)`（模型无关，二叉树即差分形式）。 -/
def secantDelta {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (V : Pos F → F) (s1 s2 : Pos F) : F :=
  (V s2 - V s1) / (s2.val - s1.val)

/-- 割线差分有效杠杆 `Ω(S₁, S₂) = Δ(S₁, S₂) * S₁ / V(S₁)`（模型无关）。 -/
def secantOmega {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (V : Pos F → F) (s1 s2 : Pos F) : F :=
  secantDelta V s1 s2 * s1.val / V s1

/-- 同一 `(τ, σ)` 下的比价函数 `q(S) = V(S) / S`。 -/
def priceRatio {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (V : Pos F → F) (s : Pos F) : F :=
  V s / s.val

/-! ## 二、Q1：非空有限盘中同步样本上的三种比价 K 线取法 -/

/-- 非空列表的最大值（按线性序）。 -/
def listMax {A : Type u} [LinearOrder A] (a : A) (rest : List A) : A :=
  rest.foldl max a

/-- 非空列表的最小值（按线性序）。 -/
def listMin {A : Type u} [LinearOrder A] (a : A) (rest : List A) : A :=
  rest.foldl min a

/-- 单根 K 线的非空同步盘中价格样本（首点为开盘，末点为收盘）。 -/
structure SyncBar (F : Type u) [Zero F] [LT F] where
  head : Pos F × Pos F
  tail : List (Pos F × Pos F)

/-- 标的一（A）盘中最高价。 -/
def SyncBar.highA {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (b : SyncBar F) : Pos F :=
  listMax b.head.1 (b.tail.map Prod.fst)

/-- 标的一（A）盘中最低价。 -/
def SyncBar.lowA {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (b : SyncBar F) : Pos F :=
  listMin b.head.1 (b.tail.map Prod.fst)

/-- 标的二（B）盘中最高价。 -/
def SyncBar.highB {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (b : SyncBar F) : Pos F :=
  listMax b.head.2 (b.tail.map Prod.snd)

/-- 标的二（B）盘中最低价。 -/
def SyncBar.lowB {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (b : SyncBar F) : Pos F :=
  listMin b.head.2 (b.tail.map Prod.snd)

/-- 取法 (a) 端点相除的比价高点：`A.high / B.high`。 -/
def SyncBar.ratioHighA {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (b : SyncBar F) : F :=
  b.highA.val / b.highB.val

/-- 取法 (a) 端点相除的比价低点：`A.low / B.low`。 -/
def SyncBar.ratioLowA {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (b : SyncBar F) : F :=
  b.lowA.val / b.lowB.val

/-- 取法 (b) 盘中同步价格的真实比价最高点：`max_i (A_i / B_i)`。 -/
def SyncBar.ratioHighB {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (b : SyncBar F) : F :=
  listMax (b.head.1.val / b.head.2.val) (b.tail.map fun p => p.1.val / p.2.val)

/-- 取法 (b) 盘中同步价格的真实比价最低点：`min_i (A_i / B_i)`。 -/
def SyncBar.ratioLowB {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (b : SyncBar F) : F :=
  listMin (b.head.1.val / b.head.2.val) (b.tail.map fun p => p.1.val / p.2.val)

/-- 取法 (c) 仅取收盘比价（单根 K 线末点比值）。 -/
def SyncBar.ratioCloseC {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (b : SyncBar F) : F :=
  let lastPt := (b.head :: b.tail).getLast (List.cons_ne_nil _ _)
  lastPt.1.val / lastPt.2.val

/-- 由盘中正股样本与定价函数 `V : Pos F → Pos F` 生成的同步派生 K 线。 -/
def SyncBar.ofDerived {F : Type u} [Zero F] [LT F]
    (V : Pos F → Pos F) (s0 : Pos F) (rest : List (Pos F)) : SyncBar F :=
  ⟨(V s0, s0), rest.map fun s => (V s, s)⟩

/-! ## 三、跨时间/变隐波状态与比价段列映射 -/

/-- 单段四个端点附带的 `(τ, σ)` 状态记录。 -/
structure SegState (F : Type u) where
  tau : Fin 4 → F
  vol : Fin 4 → F

/-- 按逐端点三元比价函数 `q(S, τ, σ)` 构造对应的跨时间比价段（前提保证每段包络与端价合法）。 -/
def mapCrossTimeSeg {F : Type u} [LinearOrder F]
    (q : F → F → F → F) (s : Seg F) (st : SegState F)
    (hlo : q s.range.lo (st.tau ⟨0, by decide⟩) (st.vol ⟨0, by decide⟩) ≤
           q s.range.hi (st.tau ⟨1, by decide⟩) (st.vol ⟨1, by decide⟩))
    (hen1 : q s.range.lo (st.tau ⟨0, by decide⟩) (st.vol ⟨0, by decide⟩) ≤
            q s.entry (st.tau ⟨2, by decide⟩) (st.vol ⟨2, by decide⟩))
    (hen2 : q s.entry (st.tau ⟨2, by decide⟩) (st.vol ⟨2, by decide⟩) ≤
            q s.range.hi (st.tau ⟨1, by decide⟩) (st.vol ⟨1, by decide⟩))
    (hex1 : q s.range.lo (st.tau ⟨0, by decide⟩) (st.vol ⟨0, by decide⟩) ≤
            q s.exit (st.tau ⟨3, by decide⟩) (st.vol ⟨3, by decide⟩))
    (hex2 : q s.exit (st.tau ⟨3, by decide⟩) (st.vol ⟨3, by decide⟩) ≤
            q s.range.hi (st.tau ⟨1, by decide⟩) (st.vol ⟨1, by decide⟩)) : Seg F :=
  ⟨s.dir,
   ⟨q s.range.lo (st.tau ⟨0, by decide⟩) (st.vol ⟨0, by decide⟩),
    q s.range.hi (st.tau ⟨1, by decide⟩) (st.vol ⟨1, by decide⟩), hlo⟩,
   s.source,
   q s.entry (st.tau ⟨2, by decide⟩) (st.vol ⟨2, by decide⟩),
   q s.exit (st.tau ⟨3, by decide⟩) (st.vol ⟨3, by decide⟩),
   ⟨hen1, hen2⟩, ⟨hex1, hex2⟩⟩

end

public section

/-! ## 四、有序域基础单调引理（`listMax` / `listMin` 与单调函数交换） -/

private theorem listMax_map_mono {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : A → B) (hf : Monotone f) (a : A) (rest : List A) :
    listMax (f a) (rest.map f) = f (listMax a rest) := by
  unfold listMax
  induction rest generalizing a with
  | nil => rfl
  | cons b tl ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [← hf.map_max]
    exact ih (max a b)

private theorem listMin_map_mono {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : A → B) (hf : Monotone f) (a : A) (rest : List A) :
    listMin (f a) (rest.map f) = f (listMin a rest) := by
  unfold listMin
  induction rest generalizing a with
  | nil => rfl
  | cons b tl ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [← hf.map_min]
    exact ih (min a b)

private theorem listMax_map_anti {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : A → B) (hf : Antitone f) (a : A) (rest : List A) :
    listMax (f a) (rest.map f) = f (listMin a rest) := by
  unfold listMax listMin
  induction rest generalizing a with
  | nil => rfl
  | cons b tl ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [← hf.map_min]
    exact ih (min a b)

private theorem listMin_map_anti {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : A → B) (hf : Antitone f) (a : A) (rest : List A) :
    listMin (f a) (rest.map f) = f (listMax a rest) := by
  unfold listMin listMax
  induction rest generalizing a with
  | nil => rfl
  | cons b tl ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [← hf.map_max]
    exact ih (max a b)

/-! ## 五、Q2 第一部分（含原 P1）：精确差分恒等式与同 `(τ, σ)` 比价退化定理 -/

section SameTimeMonotone

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- **看涨比价精确差分恒等式**（连续形式 `d(C/S)/dS = C(Ω - 1)/S²` 的离散精确版）：
对任意 `0 < S₁ < S₂` 与 `C(S₁) ≠ 0`，
`C(S₂)/S₂ - C(S₁)/S₁ = ((S₂ - S₁) * C(S₁) / (S₁ * S₂)) * (Ω(S₁, S₂) - 1)`。 -/
theorem callRatio_sub_eq (C : Pos F → F) {s1 s2 : Pos F}
    (hlt : s1 < s2) (hc1 : C s1 ≠ 0) :
    priceRatio C s2 - priceRatio C s1 =
      ((s2.val - s1.val) * C s1 / (s1.val * s2.val)) * (secantOmega C s1 s2 - 1) := by
  have hs1 : s1.val ≠ 0 := ne_of_gt s1.property
  have hs2 : s2.val ≠ 0 := ne_of_gt s2.property
  have hdiff : s2.val - s1.val ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
  unfold priceRatio secantOmega secantDelta
  field_simp [hs1, hs2, hdiff, hc1]
  ring

/-- **P1/Q2 单调不减定理**：同一 `(τ, σ)` 下，若 `C > 0` 且对一切 `S₁ < S₂` 有差分有效杠杆 `Ω(S₁, S₂) ≥ 1`，
则看涨比价 `S ↦ C(S)/S` 单调不减。 -/
theorem callRatio_monotone_of_omega_ge_one (C : Pos F → F)
    (hpos : ∀ s, 0 < C s)
    (hOmega : ∀ s1 s2 : Pos F, s1 < s2 → 1 ≤ secantOmega C s1 s2) :
    Monotone (priceRatio C) := by
  intro s1 s2 hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have hsub := callRatio_sub_eq C hlt (ne_of_gt (hpos s1))
    have hfac : 0 ≤ (s2.val - s1.val) * C s1 / (s1.val * s2.val) := by
      apply div_nonneg
      · exact mul_nonneg (sub_nonneg.mpr (le_of_lt hlt)) (le_of_lt (hpos s1))
      · exact mul_nonneg (le_of_lt s1.property) (le_of_lt s2.property)
    have hom : 0 ≤ secantOmega C s1 s2 - 1 := sub_nonneg.mpr (hOmega s1 s2 hlt)
    have hge : 0 ≤ priceRatio C s2 - priceRatio C s1 := by
      rw [hsub]; exact mul_nonneg hfac hom
    exact sub_nonneg.mp hge

/-- **P1/Q2 严格递增定理**：同一 `(τ, σ)` 下，若 `C > 0` 且对一切 `S₁ < S₂` 有 `Ω(S₁, S₂) > 1`，
则看涨比价 `S ↦ C(S)/S` 严格单调递增。 -/
theorem callRatio_strictMono_of_omega_gt_one (C : Pos F → F)
    (hpos : ∀ s, 0 < C s)
    (hOmega : ∀ s1 s2 : Pos F, s1 < s2 → 1 < secantOmega C s1 s2) :
    StrictMono (priceRatio C) := by
  intro s1 s2 hlt
  have hsub := callRatio_sub_eq C hlt (ne_of_gt (hpos s1))
  have hfac : 0 < (s2.val - s1.val) * C s1 / (s1.val * s2.val) := by
    apply div_pos
    · exact mul_pos (sub_pos.mpr hlt) (hpos s1)
    · exact mul_pos s1.property s2.property
  have hom : 0 < secantOmega C s1 s2 - 1 := sub_pos.mpr (hOmega s1 s2 hlt)
  have hgt : 0 < priceRatio C s2 - priceRatio C s1 := by
    rw [hsub]; exact mul_pos hfac hom
  exact sub_pos.mp hgt

/-- 由 `Ω > 1` 构造从正股正半轴 `Pos F` 到比价域 `F` 的严格保序嵌入 `OrderEmb`。 -/
def callRatioEmb (C : Pos F → F) (hpos : ∀ s, 0 < C s)
    (hOmega : ∀ s1 s2 : Pos F, s1 < s2 → 1 < secantOmega C s1 s2) :
    OrderEmb (Pos F) F :=
  OrderEmb.strict (priceRatio C) (callRatio_strictMono_of_omega_gt_one C hpos hOmega)

/-- **Q2/P1 看涨比价结构同构主定理（同 `τ, σ` 下比价不独立于正股技术面）**：
同一时刻 `τ`、同一隐含波动率 `σ` 下，只要 `C > 0` 且 `Ω > 1`，看涨比价段列与正股段列
在任意满足 `InterfaceLaws` 的规则（特别是默认九段规则 `R`）下满足完整的单层与整塔结构同构。 -/
theorem callRatio_structIso_same_tau_sigma {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    (C : Pos F → F) (hpos : ∀ s, 0 < C s)
    (hOmega : ∀ s1 s2 : Pos F, s1 < s2 → 1 < secantOmega C s1 s2)
    (xs : List (Seg (Pos F))) :
    StructIso r xs (xs.map (Seg.mapEmb (callRatioEmb C hpos hOmega))) :=
  structIso_of_mapEmb hlaws (callRatioEmb C hpos hOmega) xs

/-- **Q2/P1 整塔版（默认九段规则）**：看涨比价与正股的整座规范级别塔切点表完全相同。 -/
theorem callRatio_towerStructIso_carry_default (dir : CoarseDirPolicy)
    (C : Pos F → F) (hpos : ∀ s, 0 < C s)
    (hOmega : ∀ s1 s2 : Pos F, s1 < s2 → 1 < secantOmega C s1 s2)
    (base : AltSeq (Pos F)) :
    TowerStructIso RRule dir base (base.mapEmb (callRatioEmb C hpos hOmega)) :=
  towerStructIso_of_mapEmb carryNine_default_interfaceLaws dir (callRatioEmb C hpos hOmega) base

/-- **同 `(τ, σ)` 看涨期权价结构同构定理**：若 `Δ_C(S₁, S₂) > 0`，则看涨期权价段列与正股段列结构同构。 -/
theorem callPrice_structIso_same_tau_sigma {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    (C : Pos F → F) (hDelta : ∀ s1 s2 : Pos F, s1 < s2 → 0 < secantDelta C s1 s2)
    (xs : List (Seg (Pos F))) :
    StructIso r xs (xs.map (Seg.mapEmb (OrderEmb.strict C (by
      intro s1 s2 hlt
      have hd := hDelta s1 s2 hlt
      unfold secantDelta at hd
      have hsub : 0 < s2.val - s1.val := sub_pos.mpr hlt
      have hnum : 0 < C s2 - C s1 := by
        have := mul_pos hd hsub
        rwa [div_mul_cancel₀ _ (ne_of_gt hsub)] at this
      exact sub_pos.mp hnum)))) :=
  structIso_of_mapEmb hlaws _ xs

/-- **看跌比价精确差分恒等式**：
`P(S₂)/S₂ - P(S₁)/S₁ = ((P(S₂) - P(S₁)) * S₁ - P(S₁) * (S₂ - S₁)) / (S₁ * S₂)`。 -/
theorem putRatio_sub_eq (P : Pos F → F) (s1 s2 : Pos F) :
    priceRatio P s2 - priceRatio P s1 =
      ((P s2 - P s1) * s1.val - P s1 * (s2.val - s1.val)) / (s1.val * s2.val) := by
  have hs1 : s1.val ≠ 0 := ne_of_gt s1.property
  have hs2 : s2.val ≠ 0 := ne_of_gt s2.property
  unfold priceRatio
  field_simp [hs1, hs2]
  ring

/-- **看跌比价严格递减定理**：同一 `(τ, σ)` 下，仅需 `P > 0` 且 `Δ_P ≤ 0`（单调不增，无需严格减），
看跌比价 `S ↦ P(S)/S` 即严格单调递减。 -/
theorem putRatio_strictAnti_of_delta_le_zero (P : Pos F → F)
    (hpos : ∀ s, 0 < P s)
    (hDelta : ∀ s1 s2 : Pos F, s1 < s2 → secantDelta P s1 s2 ≤ 0) :
    StrictAnti (priceRatio P) := by
  intro s1 s2 hlt
  have hsub := putRatio_sub_eq P s1 s2
  have hdiff : 0 < s2.val - s1.val := sub_pos.mpr hlt
  have hple : P s2 ≤ P s1 := by
    have hd := hDelta s1 s2 hlt
    unfold secantDelta at hd
    have hmul : P s2 - P s1 ≤ 0 := by
      have := mul_nonpos_of_nonpos_of_nonneg hd (le_of_lt hdiff)
      rwa [div_mul_cancel₀ _ (ne_of_gt hdiff)] at this
    exact sub_nonpos.mp hmul
  have h1 : (P s2 - P s1) * s1.val ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hple) (le_of_lt s1.property)
  have h2 : 0 < P s1 * (s2.val - s1.val) := mul_pos (hpos s1) hdiff
  have hnum : (P s2 - P s1) * s1.val - P s1 * (s2.val - s1.val) < 0 := by
    linarith
  have hlt0 : priceRatio P s2 - priceRatio P s1 < 0 := by
    rw [hsub]
    exact div_neg_of_neg_of_pos hnum (mul_pos s1.property s2.property)
  exact sub_neg.mp hlt0

/-- **Q2/P1 看跌比价结构对偶同构主定理（同 `τ, σ` 下互为严格对偶，买点对卖点）**。 -/
theorem putRatio_structDualIso_same_tau_sigma {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    (P : Pos F → F) (hpos : ∀ s, 0 < P s)
    (hDelta : ∀ s1 s2 : Pos F, s1 < s2 → secantDelta P s1 s2 ≤ 0)
    (xs : List (Seg (Pos F))) :
    StructDualIso r xs
      (xs.map (segMapAnti (priceRatio P) (putRatio_strictAnti_of_delta_le_zero P hpos hDelta))) :=
  structDualIso_of_mapAnti hlaws (priceRatio P) (putRatio_strictAnti_of_delta_le_zero P hpos hDelta) xs

/-- **Q2/P1 整塔对偶版（默认九段规则）**。 -/
theorem putRatio_towerStructDualIso_carry_default (dir : CoarseDirPolicy)
    (P : Pos F → F) (hpos : ∀ s, 0 < P s)
    (hDelta : ∀ s1 s2 : Pos F, s1 < s2 → secantDelta P s1 s2 ≤ 0)
    (base : AltSeq (Pos F)) :
    TowerStructDualIso RRule dir base
      (altSeqMapAnti (priceRatio P) (putRatio_strictAnti_of_delta_le_zero P hpos hDelta) base) :=
  towerStructDualIso_of_mapAnti carryNine_default_interfaceLaws dir
    (priceRatio P) (putRatio_strictAnti_of_delta_le_zero P hpos hDelta) base

/-! ## 六、Q1：从原文 `009:30` 出发的三种比价 K 线取法比较定理 -/

/-- **Q1 主定理（看涨/正股同向单调联动下，取法 (a) 精确等于取法 (b)）**：
据 `009:30` 构造比价 K 线（取法为本任务选择）。若同一 `(τ, σ)` 下看涨期权 `C : Pos F → Pos F`
满足 `Δ_C ≥ 0`（随正股单调不减）且 `Ω ≥ 1`（比价 `C/S` 随正股单调不减），
则对任意非空盘中正股样本，端点相除取法 (a) 的高低点与真实盘中比价极值取法 (b) 逐值相等，
且自动满足 `ratioLowA ≤ ratioHighA`。 -/
theorem ratioBar_a_eq_b_of_call_monotone (C : Pos F → Pos F)
    (hCmono : Monotone C)
    (hOmega : ∀ s1 s2 : Pos F, s1 < s2 → 1 ≤ secantOmega (fun s => (C s).val) s1 s2)
    (s0 : Pos F) (rest : List (Pos F)) :
    let b := SyncBar.ofDerived C s0 rest
    b.ratioHighA = b.ratioHighB ∧
    b.ratioLowA = b.ratioLowB ∧
    b.ratioLowA ≤ b.ratioHighA := by
  intro b
  have hqmono : Monotone (priceRatio (fun s => (C s).val)) :=
    callRatio_monotone_of_omega_ge_one (fun s => (C s).val) (fun s => (C s).property) hOmega
  have hAhi : b.highA = C (listMax s0 rest) := by
    unfold SyncBar.highA b SyncBar.ofDerived
    simp only [List.map_map]
    exact listMax_map_mono C hCmono s0 rest
  have hAlo : b.lowA = C (listMin s0 rest) := by
    unfold SyncBar.lowA b SyncBar.ofDerived
    simp only [List.map_map]
    exact listMin_map_mono C hCmono s0 rest
  have hBhi : b.highB = listMax s0 rest := by
    unfold SyncBar.highB b SyncBar.ofDerived
    simp only [List.map_map]
    have hid : (Prod.snd ∘ fun s : Pos F => (C s, s)) = id := rfl
    rw [hid, List.map_id]
  have hBlo : b.lowB = listMin s0 rest := by
    unfold SyncBar.lowB b SyncBar.ofDerived
    simp only [List.map_map]
    have hid : (Prod.snd ∘ fun s : Pos F => (C s, s)) = id := rfl
    rw [hid, List.map_id]
  have hRhi : b.ratioHighB = priceRatio (fun s => (C s).val) (listMax s0 rest) := by
    unfold SyncBar.ratioHighB b SyncBar.ofDerived
    simp only [List.map_map]
    exact listMax_map_mono (priceRatio (fun s => (C s).val)) hqmono s0 rest
  have hRlo : b.ratioLowB = priceRatio (fun s => (C s).val) (listMin s0 rest) := by
    unfold SyncBar.ratioLowB b SyncBar.ofDerived
    simp only [List.map_map]
    exact listMin_map_mono (priceRatio (fun s => (C s).val)) hqmono s0 rest
  have hminLeMax : listMin s0 rest ≤ listMax s0 rest := by
    have haux : ∀ (x y : Pos F) (l : List (Pos F)), x ≤ y → listMin x l ≤ listMax y l := by
      intro x y l hxy
      unfold listMin listMax
      induction l generalizing x y with
      | nil => exact hxy
      | cons z tl ih =>
        simp only [List.foldl_cons]
        exact ih (min x z) (max y z) (le_trans (min_le_left x z) (le_trans hxy (le_max_left y z)))
    exact haux s0 s0 rest le_rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold SyncBar.ratioHighA; rw [hAhi, hBhi, hRhi]; rfl
  · unfold SyncBar.ratioLowA; rw [hAlo, hBlo, hRlo]; rfl
  · unfold SyncBar.ratioLowA SyncBar.ratioHighA
    rw [hAhi, hBhi, hAlo, hBlo]
    exact hqmono hminLeMax

/-- **Q1 主定理（看跌/正股反向联动下，真实极值在交叉端点取得，取法 (a) 严格失真）**：
同一 `(τ, σ)` 下看跌期权 `P : Pos F → Pos F` 满足 `Δ_P ≤ 0`（随正股单调不增）。
则：
1. 真实比价最高点恰为 `P.high / S.low`，真实比价最低点恰为 `P.low / S.high`；
2. 只要该根 K 线非退化（`S.low < S.high`），端点相除取法 (a) 必然严格低估真实最高
   （`P.high / S.high < ratioHighB`）且严格高估真实最低（`ratioLowB < P.low / S.low`）。 -/
theorem ratioBar_put_true_bounds_and_a_inexact (P : Pos F → Pos F)
    (hDelta : ∀ s1 s2 : Pos F, s1 < s2 → secantDelta (fun s => (P s).val) s1 s2 ≤ 0)
    (s0 : Pos F) (rest : List (Pos F)) :
    let b := SyncBar.ofDerived P s0 rest
    b.ratioHighB = b.highA.val / b.lowB.val ∧
    b.ratioLowB = b.lowA.val / b.highB.val ∧
    (b.lowB < b.highB → b.ratioHighA < b.ratioHighB ∧ b.ratioLowB < b.ratioLowA) := by
  intro b
  have hPanti : Antitone P := by
    intro s1 s2 hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have hd := hDelta s1 s2 hlt
      unfold secantDelta at hd
      have hdiff : 0 < s2.val - s1.val := sub_pos.mpr hlt
      have hmul : (P s2).val - (P s1).val ≤ 0 := by
        have := mul_nonpos_of_nonpos_of_nonneg hd (le_of_lt hdiff)
        rwa [div_mul_cancel₀ _ (ne_of_gt hdiff)] at this
      exact Subtype.mk_le_mk.mpr (sub_nonpos.mp hmul)
  have hqanti : Antitone (priceRatio (fun s => (P s).val)) :=
    (putRatio_strictAnti_of_delta_le_zero (fun s => (P s).val) (fun s => (P s).property) hDelta).antitone
  have hAhi : b.highA = P (listMin s0 rest) := by
    unfold SyncBar.highA b SyncBar.ofDerived
    simp only [List.map_map]
    exact listMax_map_anti P hPanti s0 rest
  have hAlo : b.lowA = P (listMax s0 rest) := by
    unfold SyncBar.lowA b SyncBar.ofDerived
    simp only [List.map_map]
    exact listMin_map_anti P hPanti s0 rest
  have hBhi : b.highB = listMax s0 rest := by
    unfold SyncBar.highB b SyncBar.ofDerived
    simp only [List.map_map]
    have hid : (Prod.snd ∘ fun s : Pos F => (P s, s)) = id := rfl
    rw [hid, List.map_id]
  have hBlo : b.lowB = listMin s0 rest := by
    unfold SyncBar.lowB b SyncBar.ofDerived
    simp only [List.map_map]
    have hid : (Prod.snd ∘ fun s : Pos F => (P s, s)) = id := rfl
    rw [hid, List.map_id]
  have hRhi : b.ratioHighB = (P (listMin s0 rest)).val / (listMin s0 rest).val := by
    unfold SyncBar.ratioHighB b SyncBar.ofDerived
    simp only [List.map_map]
    exact listMax_map_anti (priceRatio (fun s => (P s).val)) hqanti s0 rest
  have hRlo : b.ratioLowB = (P (listMax s0 rest)).val / (listMax s0 rest).val := by
    unfold SyncBar.ratioLowB b SyncBar.ofDerived
    simp only [List.map_map]
    exact listMin_map_anti (priceRatio (fun s => (P s).val)) hqanti s0 rest
  refine ⟨?_, ?_, ?_⟩
  · rw [hRhi, hAhi, hBlo]
  · rw [hRlo, hAlo, hBhi]
  · intro hlt
    rw [hRhi, hRlo]
    unfold SyncBar.ratioHighA SyncBar.ratioLowA
    rw [hAhi, hAlo, hBhi, hBlo]
    rw [hBlo, hBhi] at hlt
    constructor
    · exact div_lt_div_of_pos_left (P (listMin s0 rest)).property (listMin s0 rest).property hlt
    · exact div_lt_div_of_pos_left (P (listMax s0 rest)).property (listMin s0 rest).property hlt

/-! ## 七、Q2 第二部分（原 P5）：跨时间/变隐波比价充分条件与逆否差异来源定理 -/

/-- **三步伸缩差分充分条件（逐对端点版）**：
设三元比价函数 `q(S, τ, σ)` 满足：
1. 同 `(τ, σ)` 对 `S` 的差分斜率下界 `m_S`；
2. 对 `τ` 的差分变化率上界 `M_τ`；
3. 对 `σ` 的差分变化率上界 `M_σ`。
若两状态满足 `S₁ < S₂` 且 `(S₂ - S₁) * m_S > M_τ * |τ₂ - τ₁| + M_σ * |σ₂ - σ₁|`，
则 `q(S₁, τ₁, σ₁) < q(S₂, τ₂, σ₂)`。 -/
theorem crossTime_ratio_strict_preserve
    (q : F → F → F → F) (mS Mtau Mvol : F)
    (hS : ∀ s1 s2 tau vol, s1 < s2 → (s2 - s1) * mS ≤ q s2 tau vol - q s1 tau vol)
    (hTau : ∀ s tau1 tau2 vol, |q s tau2 vol - q s tau1 vol| ≤ Mtau * |tau2 - tau1|)
    (hVol : ∀ s tau vol1 vol2, |q s tau vol2 - q s tau vol1| ≤ Mvol * |vol2 - vol1|)
    {s1 s2 tau1 tau2 vol1 vol2 : F}
    (hlt : s1 < s2)
    (hmargin : Mtau * |tau2 - tau1| + Mvol * |vol2 - vol1| < (s2 - s1) * mS) :
    q s1 tau1 vol1 < q s2 tau2 vol2 := by
  have h1 := hS s1 s2 tau1 vol1 hlt
  have h2 := neg_le_of_abs_le (hTau s2 tau1 tau2 vol1)
  have h3 := neg_le_of_abs_le (hVol s2 tau2 vol1 vol2)
  have htel : q s2 tau2 vol2 - q s1 tau1 vol1 =
      (q s2 tau1 vol1 - q s1 tau1 vol1) +
      (q s2 tau2 vol1 - q s2 tau1 vol1) +
      (q s2 tau2 vol2 - q s2 tau2 vol1) := by ring
  have hpos : 0 < q s2 tau2 vol2 - q s1 tau1 vol1 := by
    rw [htel]
    linarith
  exact sub_pos.mp hpos

/-- 当 `q(S, τ, σ) = C(S, τ, σ) / S` 时，若全区间满足 `C(S₁, τ, σ) * (Ω - 1) / (S₁ * S₂) ≥ m_S`，
则自动满足正股比价差分斜率下界 `(S₂ - S₁) * m_S ≤ q(S₂, τ, σ) - q(S₁, τ, σ)`。 -/
theorem callRatio_slope_lower_of_omega
    (C : Pos F → F → F → F) (mS : F)
    (hpos : ∀ s tau vol, 0 < C s tau vol)
    (hbound : ∀ s1 s2 tau vol, s1 < s2 →
      mS ≤ C s1 tau vol * (secantOmega (fun s => C s tau vol) s1 s2 - 1) / (s1.val * s2.val))
    {s1 s2 : Pos F} (tau vol : F) (hlt : s1 < s2) :
    (s2.val - s1.val) * mS ≤
      priceRatio (fun s => C s tau vol) s2 - priceRatio (fun s => C s tau vol) s1 := by
  have hsub := callRatio_sub_eq (fun s => C s tau vol) hlt (ne_of_gt (hpos s1 tau vol))
  rw [hsub]
  have hb := hbound s1 s2 tau vol hlt
  have hdiff : 0 ≤ s2.val - s1.val := le_of_lt (sub_pos.mpr hlt)
  have hmul := mul_le_mul_of_nonneg_left hb hdiff
  have hrew : (s2.val - s1.val) *
      (C s1 tau vol * (secantOmega (fun s => C s tau vol) s1 s2 - 1) / (s1.val * s2.val)) =
      (s2.val - s1.val) * C s1 tau vol / (s1.val * s2.val) *
        (secantOmega (fun s => C s tau vol) s1 s2 - 1) := by ring
  rwa [hrew] at hmul

/-- **原 P5 / Q2 跨时间比价结构同构充分条件主定理**：
若两条等长、逐段同向同源的段列 `xs`（正股）与 `ys`（跨时间比价）逐端点经 `q(S, τ, σ)` 对应，
且满足差分界 `m_S, M_τ, M_σ` 与逐对裕度条件（不等端点满足 `(S_b - S_a) m_S > M_τ |Δτ| + M_σ |Δσ|`，
相等端点保持比价相等），则两段列端点序型相同，从而在任意满足 `InterfaceLaws` 的规则下结构同构。 -/
theorem crossTime_ratio_structIso_of_margin {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    (q : F → F → F → F) (mS Mtau Mvol : F)
    (hS : ∀ s1 s2 tau vol, s1 < s2 → (s2 - s1) * mS ≤ q s2 tau vol - q s1 tau vol)
    (hTau : ∀ s tau1 tau2 vol, |q s tau2 vol - q s tau1 vol| ≤ Mtau * |tau2 - tau1|)
    (hVol : ∀ s tau vol1 vol2, |q s tau vol2 - q s tau vol1| ≤ Mvol * |vol2 - vol1|)
    (xs ys : List (Seg F)) (sts : List (SegState F))
    (hlen : xs.length = ys.length) (hlenSt : sts.length = xs.length)
    (hds : ∀ (i : Nat) (x y : Seg F), xs[i]? = some x → ys[i]? = some y → x.dir = y.dir ∧ x.source = y.source)
    (hval : ∀ (i : Nat) (x y : Seg F) (st : SegState F) (c : Fin 4),
      xs[i]? = some x → ys[i]? = some y → sts[i]? = some st →
        segEnd y c = q (segEnd x c) (st.tau c) (st.vol c))
    (hmargin : ∀ (i j : Nat) (x x' : Seg F) (sti stj : SegState F) (a b : Fin 4),
      xs[i]? = some x → xs[j]? = some x' → sts[i]? = some sti → sts[j]? = some stj →
        segEnd x a < segEnd x' b →
        Mtau * |stj.tau b - sti.tau a| + Mvol * |stj.vol b - sti.vol a| <
          (segEnd x' b - segEnd x a) * mS)
    (heq : ∀ (i j : Nat) (x x' : Seg F) (sti stj : SegState F) (a b : Fin 4),
      xs[i]? = some x → xs[j]? = some x' → sts[i]? = some sti → sts[j]? = some stj →
        segEnd x a = segEnd x' b →
        q (segEnd x a) (sti.tau a) (sti.vol a) = q (segEnd x' b) (stj.tau b) (stj.vol b)) :
    SameSegOrderType xs ys ∧ StructIso r xs ys := by
  have hsot : SameSegOrderType xs ys := by
    refine ⟨hlen, hds, ?_⟩
    intro i j x x' y y' hx hx' hy hy' a b
    have hi : i < sts.length := hlenSt ▸ (List.getElem?_eq_some_iff.mp hx).1
    have hj : j < sts.length := hlenSt ▸ (List.getElem?_eq_some_iff.mp hx').1
    have hsi : sts[i]? = some sts[i] := List.getElem?_eq_getElem hi
    have hsj : sts[j]? = some sts[j] := List.getElem?_eq_getElem hj
    have hva := hval i x y sts[i] a hx hy hsi
    have hvb := hval j x' y' sts[j] b hx' hy' hsj
    rw [hva, hvb]
    constructor
    · intro hle
      rcases eq_or_lt_of_le hle with hEq | hLt
      · exact le_of_eq (heq i j x x' sts[i] sts[j] a b hx hx' hsi hsj hEq)
      · exact le_of_lt (crossTime_ratio_strict_preserve q mS Mtau Mvol hS hTau hVol hLt
          (hmargin i j x x' sts[i] sts[j] a b hx hx' hsi hsj hLt))
    · intro hyle
      by_contra hnot
      have hgt : segEnd x' b < segEnd x a := lt_of_not_ge hnot
      have hylt := crossTime_ratio_strict_preserve q mS Mtau Mvol hS hTau hVol hgt
        (hmargin j i x' x sts[j] sts[i] b a hx' hx hsj hsi hgt)
      exact not_lt_of_ge hyle hylt
  exact ⟨hsot, structIso_of_sameSegOrderType hlaws hsot⟩

/-- **Q2 逆否主定理（结构差异的唯一来源是时间损耗 `τ` 与隐含波动率 `σ` 变化）**：
在差分界 `m_S, M_τ, M_σ`（且 `0 < m_S`）下，若跨时间比价图 `ys` 与正股图 `xs` 在任何缠论结构上出现差异
（`¬ StructIso r xs ys`），则必然存在至少一对端点 `(i, a)`、`(j, b)` 使得：
1. 两者不同时同隐波（`tau_i ≠ tau_j ∨ vol_i ≠ vol_j`）；
2. 且要么 `S_a < S_b` 时时间损耗与隐波变动项压过正股价差项
   `M_τ * |τ_b - τ_a| + M_σ * |σ_b - σ_a| ≥ (S_b - S_a) * m_S`，
   要么 `S_a = S_b` 而比价不等（仍因 `τ` 或 `σ` 变动导致）。 -/
theorem crossTime_ratio_diff_implies_tau_or_sigma_change {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    (q : F → F → F → F) (mS Mtau Mvol : F)
    (hmS : 0 < mS)
    (hS : ∀ s1 s2 tau vol, s1 < s2 → (s2 - s1) * mS ≤ q s2 tau vol - q s1 tau vol)
    (hTau : ∀ s tau1 tau2 vol, |q s tau2 vol - q s tau1 vol| ≤ Mtau * |tau2 - tau1|)
    (hVol : ∀ s tau vol1 vol2, |q s tau vol2 - q s tau vol1| ≤ Mvol * |vol2 - vol1|)
    (xs ys : List (Seg F)) (sts : List (SegState F))
    (hlen : xs.length = ys.length) (hlenSt : sts.length = xs.length)
    (hds : ∀ (i : Nat) (x y : Seg F), xs[i]? = some x → ys[i]? = some y → x.dir = y.dir ∧ x.source = y.source)
    (hval : ∀ (i : Nat) (x y : Seg F) (st : SegState F) (c : Fin 4),
      xs[i]? = some x → ys[i]? = some y → sts[i]? = some st →
        segEnd y c = q (segEnd x c) (st.tau c) (st.vol c))
    (hdiff : ¬ StructIso r xs ys) :
    ∃ (i j : Nat) (x x' : Seg F) (sti stj : SegState F) (a b : Fin 4),
      xs[i]? = some x ∧ xs[j]? = some x' ∧ sts[i]? = some sti ∧ sts[j]? = some stj ∧
      (sti.tau a ≠ stj.tau b ∨ sti.vol a ≠ stj.vol b) ∧
      ((segEnd x a < segEnd x' b ∧
          (segEnd x' b - segEnd x a) * mS ≤
            Mtau * |stj.tau b - sti.tau a| + Mvol * |stj.vol b - sti.vol a|) ∨
       (segEnd x a = segEnd x' b ∧
          q (segEnd x a) (sti.tau a) (sti.vol a) ≠ q (segEnd x' b) (stj.tau b) (stj.vol b))) := by
  classical
  by_contra hno
  push Not at hno
  apply hdiff
  refine (crossTime_ratio_structIso_of_margin hlaws q mS Mtau Mvol hS hTau hVol xs ys sts
    hlen hlenSt hds hval ?_ ?_).2
  · intro i j x x' sti stj a b hx hx' hsi hsj hlt
    by_cases hsame : sti.tau a = stj.tau b ∧ sti.vol a = stj.vol b
    · rw [hsame.1, hsame.2, sub_self, sub_self, abs_zero, mul_zero, mul_zero, add_zero]
      exact mul_pos (sub_pos.mpr hlt) hmS
    · have hor : sti.tau a ≠ stj.tau b ∨ sti.vol a ≠ stj.vol b := by
        by_contra hcon
        push Not at hcon
        exact hsame hcon
      exact (hno i j x x' sti stj a b hx hx' hsi hsj hor).1 hlt
  · intro i j x x' sti stj a b hx hx' hsi hsj hEq
    by_cases hsame : sti.tau a = stj.tau b ∧ sti.vol a = stj.vol b
    · rw [hEq, hsame.1, hsame.2]
    · have hor : sti.tau a ≠ stj.tau b ∨ sti.vol a ≠ stj.vol b := by
        by_contra hcon
        push Not at hcon
        exact hsame hcon
      exact (hno i j x x' sti stj a b hx hx' hsi hsj hor).2 hEq

/-! ## 八、Q3（类比命题）：隐含波动率作为相对估值自由度的单调一一对应与独立性 -/

/-- **Q3a 严格单调定理**：同一正股价 `S`、行权价 `K`、剩余期限 `τ` 下，
若期权定价关于隐含波动率满足严格正差分 Vega，则 `σ ↦ V(σ)` 严格单调递增。 -/
theorem strictMono_price_of_pos_vega (V : Pos F → F)
    (hVega : ∀ v1 v2 : Pos F, v1 < v2 → 0 < (V v2 - V v1) / (v2.val - v1.val)) :
    StrictMono V := by
  intro v1 v2 hlt
  have hv := hVega v1 v2 hlt
  have hdiff : 0 < v2.val - v1.val := sub_pos.mpr hlt
  have hnum : 0 < V v2 - V v1 := by
    have := mul_pos hv hdiff
    rwa [div_mul_cancel₀ _ (ne_of_gt hdiff)] at this
  exact sub_pos.mp hnum

/-- **Q3a 主定理（同一 `(S, K, τ)` 下期权价格与隐含波动率严格单调一一对应）**：
在严格正差分 Vega 下：
1. 定价映射 `V : Pos F → F` 构成严格保序嵌入 `OrderEmb (Pos F) F`（且单射）；
2. 在值域 `Set.range V` 上存在唯一逆映射（隐含波动率反演函数）`impliedVol : Set.range V → Pos F`，
   满足左右逆恒等式，且 `impliedVol` 同样严格单调递增；
3. 同一 `(S, K, τ)` 下，由期权市场价反演得到的隐含波动率段列与期权价格段列结构同构。 -/
theorem impliedVol_bijection_and_strictMono {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    (V : Pos F → F)
    (hVega : ∀ v1 v2 : Pos F, v1 < v2 → 0 < (V v2 - V v1) / (v2.val - v1.val)) :
    ∃ (iv : Set.range V → Pos F),
      StrictMono V ∧
      Function.Injective V ∧
      (∀ v : Pos F, iv ⟨V v, ⟨v, rfl⟩⟩ = v) ∧
      (∀ y : Set.range V, V (iv y) = y.val) ∧
      StrictMono iv ∧
      (∀ xs : List (Seg (Pos F)),
        StructIso r xs (xs.map (Seg.mapEmb (OrderEmb.strict V (strictMono_price_of_pos_vega V hVega))))) := by
  classical
  have hSm : StrictMono V := strictMono_price_of_pos_vega V hVega
  have hInj : Function.Injective V := hSm.injective
  let iv : Set.range V → Pos F := fun y => y.property.choose
  have hRight : ∀ y : Set.range V, V (iv y) = y.val := fun y => y.property.choose_spec
  have hLeft : ∀ v : Pos F, iv ⟨V v, ⟨v, rfl⟩⟩ = v := fun v => hInj (hRight ⟨V v, ⟨v, rfl⟩⟩)
  have hIvMono : StrictMono iv := by
    intro y1 y2 hlt
    by_contra hnot
    have hge : iv y2 ≤ iv y1 := le_of_not_gt hnot
    have hvle : V (iv y2) ≤ V (iv y1) := hSm.monotone hge
    rw [hRight y1, hRight y2] at hvle
    exact not_lt_of_ge hvle hlt
  exact ⟨iv, hSm, hInj, hLeft, hRight, hIvMono,
    fun xs => structIso_of_mapEmb hlaws (OrderEmb.strict V hSm) xs⟩

/-- **Q3b 数学独立自由度定理（隐含波动率结构与正股技术面结构完全独立）**：
对任意具有逐点严格正差分 Vega 的期权定价族 `V(S, τ, σ)`：
1. 任意给定一条正股端点序列 `S_pts : List (Pos F)` 与**任意独立给定**的一条隐含波动率端点序列
   `vol_pts : List (Pos F)`（等长），对应的期权价格序列 `opt_pts` 逐点定价一致且逐点唯一反演回 `vol_pts`；
2. 特别地（分离见证），不存在任何从正股切点行 `walkRow R 0 xs_S [] 0` 决定隐含波动率切点行
   `walkRow R 0 xs_σ [] 0` 的函数 `g : List Nat → List Nat`。 -/
theorem impliedVol_independent_dof_of_stock
    (V : Pos F → F → Pos F → F)
    (hVega : ∀ s tau, ∀ v1 v2 : Pos F, v1 < v2 →
      0 < (V s tau v2 - V s tau v1) / (v2.val - v1.val)) :
    (∀ (sPts : List (Pos F)) (tauPts : List F) (volPts : List (Pos F)),
      sPts.length = volPts.length → tauPts.length = volPts.length →
      ∃ optPts : List F,
        optPts.length = volPts.length ∧
        ∀ (i : Nat) (s : Pos F) (tau : F) (v : Pos F) (p : F),
          sPts[i]? = some s → tauPts[i]? = some tau → volPts[i]? = some v → optPts[i]? = some p →
          V s tau v = p ∧ ∀ v' : Pos F, V s tau v' = p → v' = v) ∧
    (¬ ∃ g : List Nat → List Nat,
      ∀ (xsS xsV : List (Seg (Pos F))),
        xsS.length = xsV.length →
        walkRow RRule 0 xsV [] 0 = g (walkRow RRule 0 xsS [] 0)) := by
  constructor
  · intro sPts tauPts volPts hs ht
    let optPts : List F :=
      (List.range volPts.length).map fun i =>
        match sPts[i]?, tauPts[i]?, volPts[i]? with
        | some s, some tau, some v => V s tau v
        | _, _, _ => 0
    refine ⟨optPts, by simp [optPts], ?_⟩
    intro i s tau v p hsi hti hvi hpi
    have hi : i < volPts.length := (List.getElem?_eq_some_iff.mp hvi).1
    have hopt_i : optPts[i]? = some (V s tau v) := by
      simp only [optPts, List.getElem?_map, List.getElem?_range hi, Option.map_some, hsi, hti, hvi]
    rw [hopt_i] at hpi
    injection hpi with hpEq
    refine ⟨hpEq, ?_⟩
    intro v' hv'
    have hInj := (strictMono_price_of_pos_vega (V s tau) (hVega s tau)).injective
    exact hInj (hv'.trans hpEq.symm)
  · rintro ⟨g, hg⟩
    -- 构造跨宇宙保序嵌入 Nat → Pos F (n ↦ n + 1)，将 Nat 上核验好的 4 段分离见证搬运到任意宇宙 u 的 Pos F
    let embNat : OrderEmb Nat (Pos F) :=
      ⟨fun n => ⟨(n : F) + 1, by
        have hnn : (0 : F) ≤ (n : F) := Nat.cast_nonneg n
        linarith⟩, fun a b => by
        change (a : F) + 1 ≤ (b : F) + 1 ↔ a ≤ b
        exact ⟨fun h => (Nat.cast_le (α := F)).mp (by linarith),
               fun h => by have hc : (a : F) ≤ (b : F) := Nat.cast_le.mpr h; linarith⟩⟩
    have hWalkLift : ∀ (xs : List (Seg Nat)) (past : List Nat) (i : Nat),
        walkRow RRule.{u} 0 (xs.map (Seg.mapEmb embNat)) past i =
          walkRow RRule.{0} 0 xs past i := by
      intro xs past i
      have hrank : ∀ p a b,
          RRule.{u}.rank 0 (xs.map (Seg.mapEmb embNat)) p a b = RRule.{0}.rank 0 xs p a b :=
        fun p a b => carryScore_mapEmb embNat CarryNineParams.default xs p a b
      have hends : ∀ p a,
          RRule.{u}.ends 0 (xs.map (Seg.mapEmb embNat)) p a = RRule.{0}.ends 0 xs p a := by
        intro p a; unfold BlockRule.ends; simp only [List.length_map, hrank]
      have hpref : ∀ p a b,
          RRule.{u}.preferred 0 (xs.map (Seg.mapEmb embNat)) p a b = RRule.{0}.preferred 0 xs p a b := by
        intro p a b; unfold BlockRule.preferred; simp only [hrank, List.length_map, hends]
      have hwin : ∀ p a,
          winners RRule.{u} 0 (xs.map (Seg.mapEmb embNat)) p a = winners RRule.{0} 0 xs p a := by
        intro p a; unfold winners; simp only [hends, hpref]
      have hgo : ∀ (fuel : Nat) (p : List Nat) (a : Nat), xs.length - a ≤ fuel →
          walkRow RRule.{u} 0 (xs.map (Seg.mapEmb embNat)) p a = walkRow RRule.{0} 0 xs p a := by
        intro fuel
        induction fuel with
        | zero =>
          intro p a hle
          rw [walkRow, walkRow, hwin]
          split
          · rename_i j hj
            obtain ⟨_, hm⟩ := winner_mem RRule.{0} 0 xs hj
            obtain ⟨hij, hjlen, _⟩ := mem_ends RRule.{0} 0 xs hm
            omega
          · rfl
        | succ f ih =>
          intro p a hle
          rw [walkRow, walkRow, hwin]
          split
          · rename_i j hj
            obtain ⟨_, hm⟩ := winner_mem RRule.{0} 0 xs hj
            obtain ⟨hij, hjlen, _⟩ := mem_ends RRule.{0} 0 xs hm
            exact congrArg (j :: ·) (ih (a :: p) j (by omega))
          · rfl
      exact hgo (xs.length - i) past i le_rfl
    let nA0 : List (Seg Nat) := Chan.Proofs.CanonicalTower.prices [0, 2, 1, 4, 3]
    let nB0 : List (Seg Nat) := Chan.Proofs.CanonicalTower.prices [0, 1, 0, 1, 0]
    let xsA : List (Seg (Pos F)) := nA0.map (Seg.mapEmb embNat)
    let xsB : List (Seg (Pos F)) := nB0.map (Seg.mapEmb embNat)
    have hlenAB : xsA.length = xsB.length := by simp [xsA, xsB, nA0, nB0]; decide
    have hEq : walkRow RRule.{u} 0 xsA [] 0 = walkRow RRule.{u} 0 xsB [] 0 :=
      (hg xsA xsA rfl).trans (hg xsA xsB hlenAB).symm
    rw [hWalkLift nA0 [] 0, hWalkLift nB0 [] 0] at hEq
    have hA3 : walkRow RRule.{0} 0 nA0 [] 0 = [3] := by decide +kernel
    have hB0 : walkRow RRule.{0} 0 nB0 [] 0 = [] := by decide +kernel
    rw [hA3, hB0] at hEq
    cases hEq

/-! ## 九、Q5（可选）：期权对期权的日历比价 `C₁ / C₂` -/

/-- 两张同标的、同执行价、不同到期期权的日历比价 `C₁(S) / C₂(S)`。 -/
def calendarRatio (C1 C2 : Pos F → F) (s : Pos F) : F :=
  C1 s / C2 s

/-- **Q5 精确差分恒等式**（推广 P1：`C₂(S) = S` 时 `Ω₂ = 1`，即退回 P1 恒等式）：
`C₁(S₂)/C₂(S₂) - C₁(S₁)/C₂(S₁) = ((S₂ - S₁) * C₁(S₁) / (S₁ * C₂(S₂))) * (Ω₁(S₁, S₂) - Ω₂(S₁, S₂))`。 -/
theorem calendarRatio_sub_eq (C1 C2 : Pos F → F) {s1 s2 : Pos F}
    (hlt : s1 < s2) (hc1 : C1 s1 ≠ 0) (hc21 : C2 s1 ≠ 0) (hc22 : C2 s2 ≠ 0) :
    calendarRatio C1 C2 s2 - calendarRatio C1 C2 s1 =
      ((s2.val - s1.val) * C1 s1 / (s1.val * C2 s2)) *
        (secantOmega C1 s1 s2 - secantOmega C2 s1 s2) := by
  have hs1 : s1.val ≠ 0 := ne_of_gt s1.property
  have hdiff : s2.val - s1.val ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
  unfold calendarRatio secantOmega secantDelta
  field_simp [hs1, hdiff, hc1, hc21, hc22]
  ring

/-- **Q5 退化定理（同期限结构且近月有效杠杆恒大于远月时仍与正股结构同构）**。 -/
theorem calendarRatio_structIso_same_term {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    (C1 C2 : Pos F → F)
    (hp1 : ∀ s, 0 < C1 s) (hp2 : ∀ s, 0 < C2 s)
    (hOm : ∀ s1 s2 : Pos F, s1 < s2 → secantOmega C2 s1 s2 < secantOmega C1 s1 s2)
    (xs : List (Seg (Pos F))) :
    StructIso r xs (xs.map (Seg.mapEmb (OrderEmb.strict (calendarRatio C1 C2) (by
      intro s1 s2 hlt
      have hsub := calendarRatio_sub_eq C1 C2 hlt
        (ne_of_gt (hp1 s1)) (ne_of_gt (hp2 s1)) (ne_of_gt (hp2 s2))
      have hfac : 0 < (s2.val - s1.val) * C1 s1 / (s1.val * C2 s2) :=
        div_pos (mul_pos (sub_pos.mpr hlt) (hp1 s1)) (mul_pos s1.property (hp2 s2))
      have hom : 0 < secantOmega C1 s1 s2 - secantOmega C2 s1 s2 := sub_pos.mpr (hOm s1 s2 hlt)
      exact sub_pos.mp (by rw [hsub]; exact mul_pos hfac hom))))) :=
  structIso_of_mapEmb hlaws _ xs

/-- **Q5 固定正股价下的期限结构自由度**：固定同一正股价 `S` 与远月期权价 `C₂ > 0`，
若近月期权满足严格正差分 Vega，则日历比价随近月隐含波动率 `σ₁` 严格单调递增（只随期限结构变动）。 -/
theorem calendarRatio_strictMono_nearVol_at_fixed_spot
    (C1 : Pos F → F) (c2 : F) (hc2 : 0 < c2)
    (hVega1 : ∀ v1 v2 : Pos F, v1 < v2 → 0 < (C1 v2 - C1 v1) / (v2.val - v1.val)) :
    StrictMono (fun v1 : Pos F => C1 v1 / c2) := by
  intro v1 v2 hlt
  have h1 := strictMono_price_of_pos_vega C1 hVega1 hlt
  exact div_lt_div_of_pos_right h1 hc2

end SameTimeMonotone

end

end ChanLab.Option.Ratio
