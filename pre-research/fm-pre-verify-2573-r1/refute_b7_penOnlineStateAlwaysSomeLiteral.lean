module

public import Chan.Audit.Literal.PenAndSegment

/-!
# #2558 仓外否定证明：`Chan.Audit.Literal.b7_penOnlineStateAlwaysSomeLiteral`（`091:28`）

本文件用于仓外验证 `Chan.Audit.Literal.b7_penOnlineStateAlwaysSomeLiteral` 可被 #2321 裁定 R-7 的
`W8a`（首个局部分型出现之前的两根上升 K 线）在主干 `oldPenRule` 上证伪，
同时用 `W8c` 验证存在非空且返回 `some` 的正向样本，供后续 `audit` 角色 PR 入库参考。
-/

@[expose] public section

namespace Chan.Audit.Math.RefuteB7PenOnlineState

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Audit.Literal

/-- 由 `(lo, hi)` 列表构造合法原始 K 线列。 -/
def mkBars (rows : List (Int × Int)) : List (Bar Int) :=
  rows.map fun (lo, hi) => ⟨lo, max lo hi, le_max_left _ _⟩

/-- #2321 见证 `W8a` 的原始两根上升 K 线列。 -/
def rawW8a : List (Bar Int) :=
  mkBars [(0, 10), (2, 12)]

/-- #2321 见证 `W8a` 经主干包含处理后的两根合并 K 线列。 -/
def exW8a : List (MergedBar Int) :=
  klineNormalize ⟨.up⟩ rawW8a

/-- #2321 见证 `W8c` 的原始四根 K 线列（用于确认 `penOnlineState` 存在返回 `some` 的正向输入）。 -/
def rawW8c : List (Bar Int) :=
  mkBars [(0, 10), (2, 12), (1, 11), (3, 13)]

/-- #2321 见证 `W8c` 经主干包含处理后的四根合并 K 线列。 -/
def exW8c : List (MergedBar Int) :=
  klineNormalize ⟨.up⟩ rawW8c

/-- `exW8a` 满足无包含前提 `IsInclusionFree`。 -/
theorem exW8a_inclusionFree : IsInclusionFree exW8a := by
  simp only [IsInclusionFree, exW8a, rawW8a, mkBars, klineNormalize, klineNormalize.loop,
    hasInclusion, Bar.contains, mergePair, MergedBar.singleton, Span.join, List.map]
  decide

/-- `exW8a` 非空。 -/
theorem exW8a_nonempty : exW8a ≠ [] := by
  decide

/-- `exW8a` 在 `oldPenRule` 与 `.preferEarlier` 下没有局部分型，`penOnlineState` 返回 `none`。 -/
theorem exW8a_penOnlineState_none :
    penOnlineState oldPenRule exW8a .preferEarlier = none := by
  decide

/-- 正向非空见证：`exW8c` 满足前提且 `penOnlineState` 返回 `some ⟨.up, .extending⟩`。 -/
theorem exW8c_penOnlineState_some :
    IsInclusionFree exW8c ∧ exW8c ≠ [] ∧
    penOnlineState oldPenRule exW8c .preferEarlier = some ⟨.up, .extending⟩ := by
  refine ⟨?_, by decide, by decide⟩
  simp only [IsInclusionFree, exW8c, rawW8c, mkBars, klineNormalize, klineNormalize.loop,
    hasInclusion, Bar.contains, mergePair, MergedBar.singleton, Span.join, List.map]
  decide

/-- 否定字面命题 `Chan.Audit.Literal.b7_penOnlineStateAlwaysSomeLiteral`（台账组 B-7）。
见证数据为 #2321 裁定 R-7 的两根无包含上升合并 K 线列 `exW8a = [(0, 10), (2, 12)]`。
该见证非空且满足 `IsInclusionFree exW8a`，但在首个局部分型出现之前不存在保留分型，
主干 `penOnlineState oldPenRule exW8a .preferEarlier` 返回 `none`，违反存在确定在线笔状态的结论。
适用范围：否定的是未排除首个局部分型之前初始阶段的全称命题；
一旦存在保留分型，`penOnlineState` 即给出方向与阶段（正向见证见 `exW8c_penOnlineState_some`）。 -/
theorem refute_b7_penOnlineStateAlwaysSomeLiteral :
    ¬ b7_penOnlineStateAlwaysSomeLiteral := by
  intro h
  rcases h oldPenRule exW8a .preferEarlier exW8a_inclusionFree exW8a_nonempty with ⟨s, hs⟩
  rw [exW8a_penOnlineState_none] at hs
  cases hs

end Chan.Audit.Math.RefuteB7PenOnlineState
