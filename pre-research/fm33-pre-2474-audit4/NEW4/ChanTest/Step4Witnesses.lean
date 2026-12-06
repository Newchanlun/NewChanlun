import ChanTest.Reconcile7179Witnesses
import ChanExplore.RawValid
import ChanExplore.D3RawValid
import ChanExplore.ComboGate
import ChanExplore.ComboGateWellFormed
import ChanExplore.ComboGateStable
import ChanExplore.ComboVariants

namespace FM33.Step4.Witnesses

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
open FM33 (links)
open FM33.Table2474
open FM33.Combo (traceB81 winner81)
open FM33.Combo.Variants (traceD1 traceD2 traceD3)
open FM33.ComboGate (traceGateNext traceGateBoth traceGateCur runGateNext runGateBoth runGateCur)
open FM33.Step4 (rawSlice RawSegValid RawValid RawValidAll trace81NoSweep)

/-!
# 票 #2474 第四步全部内核见证（`decide +kernel`，经主干 K 线解析 `pensOfRat` 构造）

本文件以内核可验证方式固定：
1. 16 笔审计见证 `vv16`（理论最短已确认段 `RawValid` 违反，16 笔）：
   - A 项：候选 4（M4b）、组合候选 7（Combo）、D1、D2 四个算法在同一 16 笔受检 K 线链上全部确认
     原始前三笔无公共交的七笔段 `(6→13 N)`，均不满足 `RawValid`；
   - A 项对照组：现行主线 C1、旧教义 8b、仅首笔并入 C3（M4a）、去 `sweep` 对照 `trace81NoSweep`、
     单次并入 D3 在同一 16 笔链上全部满足 `RawValidAll`；
   - C 项：在 `vv16` 上组合候选 7 三步首笔并入均为 `cut.extra = 0`，仅靠确认笔连续两次 `sweep`
     （`h = 4`）单独造成缺陷；加门后 `ComboGateNext` 与 `ComboGateBoth` 均拒收切点 6，
     输出 `[(0→3 N), (3→16 O)]`（满足 `RawValidAll`），对照门 `ComboGateCur` 输出
     `[(0→3 N), (3→6 N), (6→15 O)]`（满足 `RawValid`，但开放末段仍违反 `RawValidAll`）；
2. 13 笔截断见证 `vv13`（理论最短开放段 `RawValidAll` 违反与 B.5 一致域反例，13 笔）：
   - 组合候选 7 输出 `[(0→3 N), (3→6 N), (6→13 O)]`，其已确认段全部满足 `RawValid`，
     但 `ComboGateNext` 与 `ComboGateBoth` 均与组合候选 7 分歧，输出 `[(0→3 N), (3→12 O)]`；
     从而反证「组合候选已确认段本来就 `RawValid` 时，`ComboGateNext` / `ComboGateBoth` 与其相同」不成立；
   - 对照门 `ComboGateCur` 在 `vv13` 上与组合候选 7 保持一致。
-/

/-- 第三步独立审计构造的 16 笔见证顶点列表（17 个端点，对应 16 笔，首笔向上）。 -/
def vv16 : List Int := [0, 10, 2, 16, 8, 16, 4, 12, 0, 2, 1, 10, 6, 14, 5, 10, 3]

/-- `vv16` 的前 13 笔截断顶点列表（14 个端点，对应 13 笔，首笔向上）。 -/
def vv13 : List Int := vv16.take 14

/-- 由 K 线经主干 `pensOfRat` 解析得到的 16 笔共端链。 -/
def ps16 : List (Pen ℚ) := pensOfRat (toRatList vv16)

/-- 由 K 线经主干 `pensOfRat` 解析得到的 13 笔共端链。 -/
def ps13 : List (Pen ℚ) := pensOfRat (toRatList vv13)

/-- `ps16` 的 K 线解析忠实性与共端链核验。 -/
theorem ps16_valid_chain :
    ps16.length = 16 ∧
    penSummaryRat ps16 = expectedSummaryRat .up (toRatList vv16) ∧
    ps16.IsChain links := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have h : ps16.IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) := by decide +kernel
  exact h.imp fun {_ _} hxy => hxy.2

/-- `ps13` 的 K 线解析忠实性与共端链核验。 -/
theorem ps13_valid_chain :
    ps13.length = 13 ∧
    penSummaryRat ps13 = expectedSummaryRat .up (toRatList vv13) ∧
    ps13.IsChain links := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have h : ps13.IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) := by decide +kernel
  exact h.imp fun {_ _} hxy => hxy.2

/-- `ps16` 中原始切片 `[6, 13)` 的前三笔区间为 `[4,12]`、`[0,12]`、`[0,2]`，
无公共交，主干 `segmentOfPens` 返回 `none`，但其余三项（奇数笔、共端链、顶高于底）全部成立。 -/
theorem ps16_slice_6_13_only_common_fails :
    let sl := rawSlice ps16 6 13
    sl.length = 7 ∧
    (sl.take 3).map (fun p => (p.range.lo, p.range.hi)) = [(4, 12), (0, 12), (0, 2)] ∧
    (segmentOfPens 6 (some .noGap) sl).isNone = true ∧
    (match sl with
      | a :: b :: c :: more =>
        !decide (overlapsList a.range [b.range, c.range]) &&
        (more.length % 2 == 0) &&
        decide ((a :: b :: c :: more).IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot)) &&
        advances a.dir a.start.pivot.extreme ((c :: more).getLast (by simp)).stop.pivot.extreme
      | _ => false) = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- A 项内核反例（候选 4 M4b）：在 `ps16` 上确认 `(6→13 N)`，不满足 `RawValid`。 -/
theorem c4_rawValid_counterexample :
    runC4 ps16 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 13, some .noGap), (13, 16, none)] ∧
    ¬ RawValid ps16 (runC4 ps16 0) := by
  constructor
  · decide +kernel
  · intro h
    have hmem : (6, 13, some .noGap) ∈ runC4 ps16 0 := by decide +kernel
    have hval := h (6, 13, some .noGap) hmem rfl
    have hnone : (segmentOfPens 6 (some .noGap) (rawSlice ps16 6 13)).isSome = false := by decide +kernel
    exact Bool.false_ne_true (hnone.symm.trans hval.2.2)

/-- A 项内核反例（组合候选 7 Combo）：在 `ps16` 上确认 `(6→13 N)`，不满足 `RawValid`。 -/
theorem c7_rawValid_counterexample :
    runC7 ps16 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 13, some .noGap), (13, 16, none)] ∧
    ¬ RawValid ps16 (runC7 ps16 0) := by
  constructor
  · decide +kernel
  · intro h
    have hmem : (6, 13, some .noGap) ∈ runC7 ps16 0 := by decide +kernel
    have hval := h (6, 13, some .noGap) hmem rfl
    have hnone : (segmentOfPens 6 (some .noGap) (rawSlice ps16 6 13)).isSome = false := by decide +kernel
    exact Bool.false_ne_true (hnone.symm.trans hval.2.2)

/-- A 项内核反例（变体 D1）：在 `ps16` 上确认 `(6→13 N)`，不满足 `RawValid`。 -/
theorem d1_rawValid_counterexample :
    projRows (traceD1 ps16 0) =
      [(0, 3, some .noGap), (3, 6, some .noGap), (6, 13, some .noGap), (13, 16, none)] ∧
    ¬ RawValid ps16 (projRows (traceD1 ps16 0)) := by
  constructor
  · decide +kernel
  · intro h
    have hmem : (6, 13, some .noGap) ∈ projRows (traceD1 ps16 0) := by decide +kernel
    have hval := h (6, 13, some .noGap) hmem rfl
    have hnone : (segmentOfPens 6 (some .noGap) (rawSlice ps16 6 13)).isSome = false := by decide +kernel
    exact Bool.false_ne_true (hnone.symm.trans hval.2.2)

/-- A 项内核反例（变体 D2）：在 `ps16` 上确认 `(6→13 N)`，不满足 `RawValid`。 -/
theorem d2_rawValid_counterexample :
    projRows (traceD2 ps16 0) =
      [(0, 3, some .noGap), (3, 6, some .noGap), (6, 13, some .noGap), (13, 16, none)] ∧
    ¬ RawValid ps16 (projRows (traceD2 ps16 0)) := by
  constructor
  · decide +kernel
  · intro h
    have hmem : (6, 13, some .noGap) ∈ projRows (traceD2 ps16 0) := by decide +kernel
    have hval := h (6, 13, some .noGap) hmem rfl
    have hnone : (segmentOfPens 6 (some .noGap) (rawSlice ps16 6 13)).isSome = false := by decide +kernel
    exact Bool.false_ne_true (hnone.symm.trans hval.2.2)

/-- C 项内核见证：在 `ps16` 上，加门候选 `ComboGateNext` 与 `ComboGateBoth`
拒收切点 6，输出 `[(0→3 N), (3→16 O)]`（满足 `RawValidAll`）；
对照门 `ComboGateCur` 输出 `[(0→3 N), (3→6 N), (6→15 O)]`（满足 `RawValid`，不满足 `RawValidAll`）；
不并确认笔的 C3、`trace81NoSweep` 与单次并入的 D3 均不产出缺陷段。 -/
theorem ps16_gate_and_safe_outputs :
    runGateNext ps16 0 = [(0, 3, some .noGap), (3, 16, none)] ∧
    runGateBoth ps16 0 = [(0, 3, some .noGap), (3, 16, none)] ∧
    runGateCur ps16 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 15, none)] ∧
    (runGateNext ps16 0).all (fun r => decide (RawSegValid ps16 r)) = true ∧
    (runGateBoth ps16 0).all (fun r => decide (RawSegValid ps16 r)) = true ∧
    (projRows (traceD3 ps16 0)).all (fun r => decide (RawSegValid ps16 r)) = true ∧
    (projRows (trace81NoSweep ps16 0)).all (fun r => decide (RawSegValid ps16 r)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- C 项内核见证（仅确认笔并入单独成因）：在 `ps16` 上，组合候选 7 连续三段确认过程中，
首笔并入 `cut.extra` 恒为 `0`（从未发生首笔并入），仅第一段确认笔 `7→8` 经两次 `sweep`
删除 4 笔（`h = 4`）便单独造成 `(6→13 N)` 违反 `RawValid`。 -/
theorem ps16_sweep_alone_causes_violation :
    (match winner81 0 0 ps16 with
      | none => false
      | some w1 =>
        let k1 := w1.row.confirmIdx.getD 0
        let (qs1, h1) := FM33.Absorb.B.reduceB w1.cut w1.row.seg.endedBy k1 (ps16.drop (w1.size + 1))
        match winner81 0 0 qs1 with
        | none => false
        | some w2 =>
          let k2 := w2.row.confirmIdx.getD 0
          let (qs2, h2) := FM33.Absorb.B.reduceB w2.cut w2.row.seg.endedBy k2 (qs1.drop (w2.size + 1))
          match winner81 0 0 qs2 with
          | none => false
          | some w3 =>
            w1.cut.extra == 0 && h1 == 4 &&
            w2.cut.extra == 0 && h2 == 0 &&
            w3.cut.extra == 0) = true := by
  decide +kernel

/-- B.5 一致域关键内核反例（13 笔截断 `ps13`）：
在 `ps13` 上，组合候选 7 输出 `[(0→3 N), (3→6 N), (6→13 O)]`，其全部已确认段满足 `RawValid`；
但因开放尾段 `(6→13 O)` 原始前三笔无交，`ComboGateNext` 与 `ComboGateBoth` 在切点 6 拒收，
输出 `[(0→3 N), (3→12 O)]`，从而与组合候选 7 分歧。对照门 `ComboGateCur` 则与组合候选 7 保持一致。 -/
theorem gateNext_both_disagree_when_combo_rawValid :
    runC7 ps13 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 13, none)] ∧
    RawValid ps13 (runC7 ps13 0) ∧
    ¬ RawValidAll ps13 (runC7 ps13 0) ∧
    runGateNext ps13 0 = [(0, 3, some .noGap), (3, 12, none)] ∧
    runGateBoth ps13 0 = [(0, 3, some .noGap), (3, 12, none)] ∧
    runGateNext ps13 0 ≠ runC7 ps13 0 ∧
    runGateBoth ps13 0 ≠ runC7 ps13 0 ∧
    runGateCur ps13 0 = runC7 ps13 0 := by
  have hc7 : runC7 ps13 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 13, none)] := by decide +kernel
  have hgn : runGateNext ps13 0 = [(0, 3, some .noGap), (3, 12, none)] := by decide +kernel
  have hgb : runGateBoth ps13 0 = [(0, 3, some .noGap), (3, 12, none)] := by decide +kernel
  have hgc : runGateCur ps13 0 = runC7 ps13 0 := by decide +kernel
  refine ⟨hc7, ?_, ?_, hgn, hgb, ?_, ?_, hgc⟩
  · intro r hr hconf
    rw [hc7] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · simp at hconf
  · intro hall
    have hmem : (6, 13, none) ∈ runC7 ps13 0 := by rw [hc7]; simp
    have hval := hall (6, 13, none) hmem
    have hnone : (segmentOfPens 6 none (rawSlice ps13 6 13)).isSome = false := by decide +kernel
    exact Bool.false_ne_true (hnone.symm.trans hval.2.2)
  · rw [hgn, hc7]; decide
  · rw [hgb, hc7]; decide

/-- C 项 16 笔见证演化关键前缀核验（`k = 8, 10, 12, 13, 16`）：
展示确认笔并入发生在第 10 笔与第 12 笔，分歧首次出现在第 13 笔，缺陷已确认段固化在第 16 笔。 -/
theorem ps16_prefix_evolution :
    runC7 (ps16.take 8) 0 = [(0, 3, some .noGap), (3, 8, none)] ∧
    runGateNext (ps16.take 8) 0 = [(0, 3, some .noGap), (3, 8, none)] ∧
    runC7 (ps16.take 10) 0 = [(0, 3, some .noGap), (3, 10, none)] ∧
    runGateNext (ps16.take 10) 0 = [(0, 3, some .noGap), (3, 10, none)] ∧
    runC7 (ps16.take 12) 0 = [(0, 3, some .noGap), (3, 12, none)] ∧
    runGateNext (ps16.take 12) 0 = [(0, 3, some .noGap), (3, 12, none)] ∧
    runC7 (ps16.take 13) 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 13, none)] ∧
    runGateNext (ps16.take 13) 0 = [(0, 3, some .noGap), (3, 12, none)] ∧
    runC7 (ps16.take 16) 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 13, some .noGap), (13, 16, none)] ∧
    runGateNext (ps16.take 16) 0 = [(0, 3, some .noGap), (3, 16, none)] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end FM33.Step4.Witnesses
