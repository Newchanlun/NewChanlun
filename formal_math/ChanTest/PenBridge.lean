module

public import Chan.Proofs.PenBridge

/-!
# 取笔桥接的边界见证与非空真内核见证

本模块配合 `Chan.Proofs.PenBridge` 给出两组纯笔内核见证（不涉及任何线段定义或 `Seg` 构造）：
1. 两条边界见证：
   - `witness_raw_pen_type_violates_geometry`：`Pen` 类型本身不带价格方向证书，绕过 `parsePens`
     手造的合法 `Pen Int` 实例可以违反 `penGeometry`。
   - `witness_kline_append_not_pen_prefix`：在 `[1, 0, 1, 2, 3, 4, 3]` 末尾追加 `[5, 4]` 后重新调用
     `parsePens`，唯一的上笔由 `0 → 4` 改为 `0 → 5`，旧笔表不是新笔表的前缀。
2. 非空真见证：
   - `witness_sample79_pens_bridge`：第 79 课上图折线取笔在全部具名规则、破平策略与包含初向下均产出
     11 笔，并满足共端 `penLinks` 与双向几何 `penGeometry`。
   - `witness_init_policy_split_nonvacuous`、`witness_non_inclusion_free_nonvacuous`、
     `witness_tie_policy_split_nonvacuous`：证实两种包含初向、含相邻包含对的原始合并列、两种破平策略
     均实际产出非空合法笔且结果可区分。
-/

@[expose] public section

namespace ChanTest.PenBridge

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open Chan.Proofs.PenBridge

def mkPt (v : Int) : Bar Int := ⟨v, v, le_rfl⟩

def mkMerged (i : Nat) (lo hi : Int) (h : lo ≤ hi) : MergedBar Int :=
  ⟨⟨lo, hi, h⟩, ⟨i, i, Nat.le_refl _⟩, i, i⟩

def interpLeg (a b : Int) (steps : Nat) : List (Bar Int) :=
  (List.range steps).map fun k =>
    let v := a * (steps : Int) + (b - a) * (k : Int)
    mkPt v

def polylineBars (steps : Nat) : List Int → List (Bar Int)
  | [] => []
  | [v] => [mkPt (v * (steps : Int))]
  | a :: b :: rest => interpLeg a b steps ++ polylineBars steps (b :: rest)

/-! ## 边界见证一：`Pen` 类型本身不带价格方向证书 -/

def badBottom : LocalFractal Int :=
  ⟨0, mkMerged 0 11 11 le_rfl, mkMerged 1 10 10 le_rfl, mkMerged 2 11 11 le_rfl, .bottom, by decide⟩

def badTop : LocalFractal Int :=
  ⟨3, mkMerged 3 1 1 le_rfl, mkMerged 4 2 2 le_rfl, mkMerged 5 1 1 le_rfl, .top, by decide⟩

/-- 绕过 `parsePens` 手造的合法 `Pen Int`：起分型为底（极值 10），止分型为顶（极值 2），方向向上但价格下行。 -/
def syntheticBackwardPen : Pen Int :=
  ⟨⟨badBottom, none, by simp⟩, ⟨badTop, some badBottom, by decide⟩, rfl⟩

/-- 手造合法笔可以违反 `advances` 与 `penGeometry .down`，说明双向几何依赖 `parsePens` 的分型链而非 `Pen` 类型自带。 -/
theorem witness_raw_pen_type_violates_geometry :
    syntheticBackwardPen.dir = .up ∧
    syntheticBackwardPen.start.pivot.extreme = 10 ∧
    syntheticBackwardPen.stop.pivot.extreme = 2 ∧
    advances syntheticBackwardPen.dir syntheticBackwardPen.start.pivot.extreme
      syntheticBackwardPen.stop.pivot.extreme = false ∧
    ¬ penGeometry .down [syntheticBackwardPen] := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro hg
  have hfit := hg syntheticBackwardPen (by simp) (by decide)
  have hnear : (10 : Int) = 2 := by
    simpa [penFits, penNear, Pen.range, syntheticBackwardPen, badBottom, badTop,
      LocalFractal.extreme, mkMerged] using hfit.1.symm
  omega

/-! ## 边界见证二：K 线追加后重新取笔会改写笔前缀 -/

/-- 基础短折线 `[1, 0, 1, 2, 3, 4, 3]`，老笔向下标 1 到 5 形成唯一上笔 `0 → 4`。 -/
def klinePrefixBase : List (Bar Int) :=
  [mkPt 1, mkPt 0, mkPt 1, mkPt 2, mkPt 3, mkPt 4, mkPt 3]

/-- 追加的两根点 K 线 `[5, 4]`。 -/
def klinePrefixExtra : List (Bar Int) :=
  [mkPt 5, mkPt 4]

/-- 追加 `[5, 4]` 后重新取笔，唯一上笔由 `0 → 4` 改为 `0 → 5`，原笔表不再是新笔表的前缀。 -/
theorem witness_kline_append_not_pen_prefix :
    let p1 := parsePens oldPenRule (klineNormalize ⟨.up⟩ klinePrefixBase)
    let p2 := parsePens oldPenRule (klineNormalize ⟨.up⟩ (klinePrefixBase ++ klinePrefixExtra))
    p1.length = 1 ∧ p2.length = 1 ∧
    p1.map (fun p => (p.dir, p.start.pivot.extreme, p.stop.pivot.extreme)) = [(.up, 0, 4)] ∧
    p2.map (fun p => (p.dir, p.start.pivot.extreme, p.stop.pivot.extreme)) = [(.up, 0, 5)] ∧
    p1.isPrefixOf p2 = false := by
  decide +kernel

/-! ## 非空真内核见证 -/

/-- 第 79 课上图折线（顶点 `[0, 10, 4, 12, 8, 10, 6, 8, 2, 6, 4, 8]`，每段 5 步并加首尾翼）。 -/
def sample79Bars : List (Bar Int) :=
  [mkPt 1] ++ polylineBars 5 [0, 10, 4, 12, 8, 10, 6, 8, 2, 6, 4, 8] ++ [mkPt 39]

/-- 非空真见证：在 `sample79Bars` 上，全部具名规则、两种破平策略与两种包含初向均产出 11 笔，
且主路径输出同时满足共端 `penLinks` 与双向几何 `penGeometry`。 -/
theorem witness_sample79_pens_bridge :
    let count (pol : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) :=
      (parsePens r (klineNormalize pol sample79Bars) tie).length
    let ps := parsePens oldPenRule (klineNormalize ⟨.up⟩ sample79Bars)
    count ⟨.up⟩ oldPenRule .preferEarlier = 11 ∧
    count ⟨.up⟩ oldPenRule .preferLater = 11 ∧
    count ⟨.down⟩ oldPenRule .preferEarlier = 11 ∧
    count ⟨.up⟩ newPenRule .preferEarlier = 11 ∧
    count ⟨.up⟩ sixBarPenRule .preferEarlier = 11 ∧
    count ⟨.up⟩ (disjointFractalPenRule oldPenRule) .preferEarlier = 11 ∧
    count ⟨.down⟩ (disjointFractalPenRule newPenRule) .preferLater = 11 ∧
    ps.IsChain penLinks ∧
    (∀ d', penGeometry d' ps) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    parsePens_klineNormalize_isChain_links ⟨.up⟩ oldPenRule sample79Bars,
    parsePens_klineNormalize_penGeometry ⟨.up⟩ oldPenRule sample79Bars⟩

/-- 首对 `[2, 4]` 与 `[3, 3]` 存在包含关系的输入列，用于分离 `InitIncludePolicy` 的两种初向。 -/
def policySplitBars : List (Bar Int) :=
  [⟨2, 4, by decide⟩, mkPt 3, mkPt 1, mkPt 2, mkPt 3, mkPt 4, mkPt 5, mkPt 4]

/-- 两种初始包含方向在 `policySplitBars` 上产出互异的合并列与互异的单笔输出，均满足桥接前提。 -/
theorem witness_init_policy_split_nonvacuous :
    let bUp := klineNormalize ⟨.up⟩ policySplitBars
    let bDn := klineNormalize ⟨.down⟩ policySplitBars
    let pUp := parsePens oldPenRule bUp
    let pDn := parsePens oldPenRule bDn
    bUp ≠ bDn ∧ pUp.length = 1 ∧ pDn.length = 1 ∧ pUp ≠ pDn ∧
    (pUp.IsChain penLinks ∧ ∀ d', penGeometry d' pUp) ∧
    (pDn.IsChain penLinks ∧ ∀ d', penGeometry d' pDn) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨parsePens_klineNormalize_isChain_links ⟨.up⟩ oldPenRule policySplitBars,
     parsePens_klineNormalize_penGeometry ⟨.up⟩ oldPenRule policySplitBars⟩,
    ⟨parsePens_klineNormalize_isChain_links ⟨.down⟩ oldPenRule policySplitBars,
     parsePens_klineNormalize_penGeometry ⟨.down⟩ oldPenRule policySplitBars⟩⟩

/-- 未经包含处理且含相邻等区间包含对的原始 `MergedBar Int` 序列。 -/
def nonInclFreeBars : List (MergedBar Int) :=
  [mkMerged 0 1 1 le_rfl, mkMerged 1 0 0 le_rfl, mkMerged 2 1 1 le_rfl,
   mkMerged 3 2 2 le_rfl, mkMerged 4 2 2 le_rfl, mkMerged 5 3 3 le_rfl,
   mkMerged 6 4 4 le_rfl, mkMerged 7 3 3 le_rfl]

/-- 不满足 `IsInclusionFree` 的原始合并列仍可经 `parsePens` 产出 1 笔并满足共端与双向几何。 -/
theorem witness_non_inclusion_free_nonvacuous :
    let ps := parsePens oldPenRule nonInclFreeBars
    ¬ IsInclusionFree nonInclFreeBars ∧
    ps.length = 1 ∧
    ps.IsChain penLinks ∧
    (∀ d', penGeometry d' ps) := by
  refine ⟨?_, by decide +kernel,
    parsePens_isChain_links oldPenRule nonInclFreeBars,
    parsePens_penGeometry oldPenRule nonInclFreeBars⟩
  intro h
  have h34 : ¬ hasInclusion (mkMerged 3 2 2 le_rfl).range (mkMerged 4 2 2 le_rfl).range := by
    have h1 := (List.isChain_cons_cons.mp h).2
    have h2 := (List.isChain_cons_cons.mp h1).2
    have h3 := (List.isChain_cons_cons.mp h2).2
    exact (List.isChain_cons_cons.mp h3).1
  exact h34 (Or.inl ⟨le_rfl, le_rfl⟩)

/-- 含等高双顶 `[1, 0, 1, 2, 3, 4, 3, 4, 3]` 的点 K 线序列，用于分离两种破平策略。 -/
def tieSplitBars : List (Bar Int) :=
  [mkPt 1, mkPt 0, mkPt 1, mkPt 2, mkPt 3, mkPt 4, mkPt 3, mkPt 4, mkPt 3]

/-- `.preferEarlier` 与 `.preferLater` 在 `tieSplitBars` 上分别选出下标 4 与 6 的顶分型，均满足桥接前提。 -/
theorem witness_tie_policy_split_nonvacuous :
    let bs := klineNormalize ⟨.up⟩ tieSplitBars
    let pE := parsePens oldPenRule bs .preferEarlier
    let pL := parsePens oldPenRule bs .preferLater
    pE.length = 1 ∧ pL.length = 1 ∧
    pE.map (fun p => p.stop.pivot.first) = [4] ∧
    pL.map (fun p => p.stop.pivot.first) = [6] ∧
    (pE.IsChain penLinks ∧ ∀ d', penGeometry d' pE) ∧
    (pL.IsChain penLinks ∧ ∀ d', penGeometry d' pL) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨parsePens_klineNormalize_isChain_links ⟨.up⟩ oldPenRule tieSplitBars .preferEarlier,
     parsePens_klineNormalize_penGeometry ⟨.up⟩ oldPenRule tieSplitBars .preferEarlier⟩,
    ⟨parsePens_klineNormalize_isChain_links ⟨.up⟩ oldPenRule tieSplitBars .preferLater,
     parsePens_klineNormalize_penGeometry ⟨.up⟩ oldPenRule tieSplitBars .preferLater⟩⟩

end ChanTest.PenBridge
