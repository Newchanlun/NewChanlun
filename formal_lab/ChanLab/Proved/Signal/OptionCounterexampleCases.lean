module

public import ChanLab.Proved.Signal.OptionGreeksModel
public import ChanLab.Proved.Tower.Polyline

/-!
# 期权 K 线结构分岔的内核反例见证（#2634 猜想第三批壬，K3 与 K4）

本模块提供 `decide +kernel` 核验的 K3 与 K4 最小反例见证及辅助构造，供 `ChanLab.Refuted.Signal`
下各已否证陈述直接引用。K3 用 `Tower.segsOfPts` 生成正股段列，再逐段作内在价值截断；
K4 两侧各用 `Tower.segsOfPts`，同价也成段，source 取相邻点下标。

1. K3 内在价值截断（`K = 2`）：
   - `k3CenterWitness`（3 段 `[1, 0, 3, 2]`）：正股 0 个中枢，截断后凭空生出 1 个 `[0, 0]` 中枢；
   - `k3CutWitness`（4 段 `[0, 1, 0, 3, 2]`）：正股切点 `[3]`，截断后消失为 `[]`；
   - `k3P3bWitness`（5 段 `[1, 0, 1, 0, 3, 2]`）：正股切点 `5` 为类三买，截断后切点与类三买均消失。
2. K4 时间损耗与美式 CRR 衰减：
   - `k4CenterStock` / `k4CenterOpt`（3 段 `[0, 1, 0, 1]`，`10 * S - 4 * t`）：正股 1 个中枢，期权中枢消失；
   - `k4CRRCenterStock` / `k4CRRCenterOpt`（4 步美式 CRR `u = 3/2, d = 1/2, R = 1, K = 10`，
     正股横盘 `[10, 11, 10, 11]` 全程 `S ≥ K`）：正股 1 个中枢，期权严格交替但中枢完全消失；
   - `k4P3bLostStock` / `k4P3bLostOpt`（5 段 `[1, 0, 1, 0, 3, 2]`，`10 * S - 4 * t`）：正股切点 `5` 有类三买，期权丢失；
   - `k4FlipStock` / `k4FlipOpt`（8 段 `[0, 1, 0, 1, 0, 1, 0, 3, 2]`，`10 * S - 3 * t`）：
     正股在切点 `8` 有类三买且全程无类三卖，期权在切点 `5` 反向给出类三卖。
-/

-- Lean 按需生成方程和消去原理。这里先解析签名，下面的 export 才能把旧名直接指向同一条声明。
namespace ChanLab.Tower
variable (_ : type_of% @segsOfPts.eq_1) (_ : type_of% @segsOfPts.eq_def) (_ : type_of% @segsOfPts.eq_unfold)
variable (_ : type_of% @segsOfPts.fun_cases)
end ChanLab.Tower

namespace ChanLab.Signal

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Defs.Signal ChanLab.Tower ChanLab.Signal.OptionGreeks ChanLab.Signal.AmericanCRR

@[expose] public section

export ChanLab.Tower (segsOfPts)

/-- 线性时间衰减变换：`t` 处端点 `p ↦ M * p - θ * t`。 -/
def applyLinearDrift (M θ : Int) (pts : List Int) : List Int :=
  (pts.zip (List.range pts.length)).map (fun p => M * p.1 - θ * (p.2 : Int))

/-- 美式 CRR 沿时间步递减的端点变换：`t` 处端点 `p ↦ amerCall P (n0 - t) p`。 -/
def applyAmerCallDecay (P : CRRParams) (n0 : Nat) (pts : List ℚ) : List ℚ :=
  (pts.zip (List.range pts.length)).map (fun p => amerCall P (n0 - p.2) p.1)

/-- 4 步美式 CRR 反例参数：`u = 3/2, d = 1/2, R = 1, K = 10`。 -/
def crrDriftParams : CRRParams :=
  ⟨3 / 2, 1 / 2, 1, 10, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- K3 最短中枢分岔反例（3 段 `[1, 0, 3, 2]`，`K = 2`）。 -/
def k3CenterWitness : Zigzag Int :=
  ⟨⟨segsOfPts ([1, 0, 3, 2] : List Int), by decide +kernel⟩, by decide +kernel⟩

/-- K3 最短切点分岔反例（4 段 `[0, 1, 0, 3, 2]`，`K = 2`）。 -/
def k3CutWitness : Zigzag Int :=
  ⟨⟨segsOfPts ([0, 1, 0, 3, 2] : List Int), by decide +kernel⟩, by decide +kernel⟩

/-- K3 最短类三买消失反例（5 段 `[1, 0, 1, 0, 3, 2]`，`K = 2`）。 -/
def k3P3bWitness : Zigzag Int :=
  ⟨⟨segsOfPts ([1, 0, 1, 0, 3, 2] : List Int), by decide +kernel⟩, by decide +kernel⟩

/-- K4 线性衰减中枢消失 3 段反例：正股 `[0, 1, 0, 1]`。 -/
def k4CenterStock : Zigzag Int :=
  ⟨⟨segsOfPts ([0, 1, 0, 1] : List Int), by decide +kernel⟩, by decide +kernel⟩

/-- K4 线性衰减中枢消失 3 段反例：期权 `10 * S - 4 * t`（`[0, 6, -8, -2]`）。 -/
def k4CenterOpt : Zigzag Int :=
  ⟨⟨segsOfPts (applyLinearDrift 10 4 [0, 1, 0, 1]), by decide +kernel⟩, by decide +kernel⟩

/-- K4 美式 CRR 中枢消失 3 段反例：正股 `[10, 11, 10, 11]`（全程 `S ≥ K = 10`）。 -/
def k4CRRCenterStock : Zigzag ℚ :=
  ⟨⟨segsOfPts ([10, 11, 10, 11] : List ℚ), by decide +kernel⟩, by decide +kernel⟩

/-- K4 美式 CRR 中枢消失 3 段反例：期权 `amerCall crrDriftParams (4 - t) S`。 -/
def k4CRRCenterOpt : Zigzag ℚ :=
  ⟨⟨segsOfPts (applyAmerCallDecay crrDriftParams 4 [10, 11, 10, 11]), by decide +kernel⟩,
    by decide +kernel⟩

/-- K4 类三买消失 5 段反例：正股 `[1, 0, 1, 0, 3, 2]`。 -/
def k4P3bLostStock : Zigzag Int :=
  ⟨⟨segsOfPts ([1, 0, 1, 0, 3, 2] : List Int), by decide +kernel⟩, by decide +kernel⟩

/-- K4 类三买消失 5 段反例：期权 `10 * S - 4 * t`（`[10, -4, 2, -12, 14, 0]`）。 -/
def k4P3bLostOpt : Zigzag Int :=
  ⟨⟨segsOfPts (applyLinearDrift 10 4 [1, 0, 1, 0, 3, 2]), by decide +kernel⟩, by decide +kernel⟩

/-- K4 类三买翻转类三卖 8 段反例：正股 `[0, 1, 0, 1, 0, 1, 0, 3, 2]`。 -/
def k4FlipStock : Zigzag Int :=
  ⟨⟨segsOfPts ([0, 1, 0, 1, 0, 1, 0, 3, 2] : List Int), by decide +kernel⟩, by decide +kernel⟩

/-- K4 类三买翻转类三卖 8 段反例：期权 `10 * S - 3 * t`。 -/
def k4FlipOpt : Zigzag Int :=
  ⟨⟨segsOfPts (applyLinearDrift 10 3 [0, 1, 0, 1, 0, 1, 0, 3, 2]), by decide +kernel⟩,
    by decide +kernel⟩

end

public section

/-- 内核核验：K3 3 段反例中，正股 0 个中枢，截断后变为 1 个中枢。 -/
theorem k3CenterWitness_kernel :
    (greedyCenters .maxExt (k3CenterWitness.toAltSeq.items.map (callIntrinsicSeg 2)) 0
        (k3CenterWitness.toAltSeq.items.map (callIntrinsicSeg 2)).length).length = 1 ∧
    (greedyCenters .maxExt k3CenterWitness.toAltSeq.items 0
        k3CenterWitness.toAltSeq.items.length).length = 0 := by
  decide +kernel

/-- 内核核验：K3 4 段反例中，正股默认九段规则切点为 `[3]`，截断后消失为 `[]`。 -/
theorem k3CutWitness_kernel :
    walkRow (carryNineRule CarryNineParams.default) 0
        (k3CutWitness.toAltSeq.items.map (callIntrinsicSeg 2)) [] 0 = [] ∧
    walkRow (carryNineRule CarryNineParams.default) 0 k3CutWitness.toAltSeq.items [] 0 = [3] := by
  decide +kernel

/-- 内核核验：K3 5 段反例中，正股在切点 `5` 有类三买，截断后消失。 -/
theorem k3P3bWitness_kernel :
    ((decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
        k3P3bWitness.toAltSeq.items).map (fun d => isPseudoThirdBuy d 5)) = some true ∧
    ((decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
        (k3P3bWitness.toAltSeq.items.map (callIntrinsicSeg 2))).map
        (fun d => isPseudoThirdBuy d 5)) = some false := by
  decide +kernel

/-- 内核核验：K4 线性衰减 3 段反例中，正股 1 个中枢，期权 0 个中枢。 -/
theorem k4Center_kernel :
    (greedyCenters .maxExt k4CenterOpt.toAltSeq.items 0 k4CenterOpt.toAltSeq.items.length).length = 0 ∧
    (greedyCenters .maxExt k4CenterStock.toAltSeq.items 0 k4CenterStock.toAltSeq.items.length).length = 1 := by
  decide +kernel

/-- 内核核验：K4 美式 CRR 4 步衰减反例中，正股 1 个中枢，期权 0 个中枢。 -/
theorem k4CRRCenter_kernel :
    (greedyCenters .maxExt k4CRRCenterOpt.toAltSeq.items 0 k4CRRCenterOpt.toAltSeq.items.length).length = 0 ∧
    (greedyCenters .maxExt k4CRRCenterStock.toAltSeq.items 0 k4CRRCenterStock.toAltSeq.items.length).length = 1 := by
  decide +kernel

/-- 内核核验：K4 线性衰减 5 段反例中，正股切点 `5` 有类三买，期权消失。 -/
theorem k4P3bLost_kernel :
    ((decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
        k4P3bLostStock.toAltSeq.items).map (fun d => isPseudoThirdBuy d 5)) = some true ∧
    ((decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
        k4P3bLostOpt.toAltSeq.items).map (fun d => isPseudoThirdBuy d 5)) = some false := by
  decide +kernel

/-- 内核核验：K4 线性衰减 8 段反例中，正股切点 `8` 有类三买且前 12 位无类三卖，期权切点 `5` 反向给出类三卖。 -/
theorem k4Flip_kernel :
    ((decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
        k4FlipStock.toAltSeq.items).map (fun d => isPseudoThirdBuy d 8)) = some true ∧
    ((decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
        k4FlipStock.toAltSeq.items).map
        (fun d => (List.range 12).all (fun c => !isPseudoThirdSell d c))) = some true ∧
    ((decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
        k4FlipOpt.toAltSeq.items).map (fun d => isPseudoThirdSell d 5)) = some true := by
  decide +kernel

/-- 越界切点 `d.steps.length + 2 ≤ c` 上 `isPseudoThirdSell d c = false`。 -/
theorem isPseudoThirdSell_gt_len {P : Type _} [LinearOrder P]
    {d : Decomposition P} {c : Nat} (hc : d.steps.length + 2 ≤ c) :
    isPseudoThirdSell d c = false := by
  unfold isPseudoThirdSell thirdPoint thirdGeometry
  have hge2 : ¬ c < 2 := by omega
  have hpnone : d.prices? (c - 2) = none := by
    unfold Decomposition.prices?
    exact dite_eq_right (by omega)
  simp [hge2, hpnone]

export ChanLab.Tower (segsOfPts.eq_1 segsOfPts.eq_def segsOfPts.eq_unfold segsOfPts.fun_cases)

end

end ChanLab.Signal
