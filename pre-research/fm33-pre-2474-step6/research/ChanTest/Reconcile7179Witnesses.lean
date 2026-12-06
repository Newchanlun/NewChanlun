import ChanExplore.Reconcile7179
import ChanTest.Table2474Input
import ChanTest.ClosedFixtures

namespace FM33.Reconcile7179.Witnesses

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
open FM33 FM33.Reconcile7179 FM33.Table2474

/-- 在转折点 `pivot` 处应用组合候选的首笔约化 `Absorb.reduce`，返回约化后的转折后笔列与净删笔数。 -/
def reduceAfterAt {P : Type _} [LinearOrder P] (d : Dir) (pens : List (Pen P)) (pivot : Nat) :
    Option (List (Pen P) × Nat) :=
  match pens.drop pivot with
  | f :: xs => (FM33.Absorb.reduce d f xs).map fun c => (c.apply xs, c.extra)
  | [] => none

/-- 在转折点 `pivot` 处应用纯前向 `071:42` 首笔约化 `cutForward`。 -/
def cutForwardAfterAt {P : Type _} [LinearOrder P] (d : Dir) (pens : List (Pen P)) (pivot : Nat) :
    Option (List (Pen P) × Nat) :=
  match pens.drop pivot with
  | f :: xs => (cutForward d f xs).map fun c => (c.apply xs, c.extra)
  | [] => none

/-- 在转折点 `pivot` 处应用 M4b 完整约化 `reduceB`（首笔并入加确认笔 `sweep` 并入）。 -/
def reduceBAfterAt {P : Type _} [LinearOrder P] (d : Dir) (pens : List (Pen P)) (pivot : Nat) :
    Option (List (Pen P) × Nat × Nat) :=
  match pens.drop pivot with
  | f :: xs =>
    match fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs with
    | none => none
    | some k =>
      (FM33.Absorb.cutAt d f xs k).map fun c =>
        let (qs, h) := FM33.Absorb.B.reduceB c (some .noGap) k xs
        (qs, c.extra, h)
  | [] => none

/-- 核对第 79 课单个输入在顶点 3 处的两种作用方式：
原始笔列上 `Rule71 = false` 且现行主线不切；
首笔约化（`reduce` 与 `cutForward` 均将 34、56 合并为 36，`extra = 2`）后 `Rule71 = true` 且组合候选确认第一种。 -/
def checkLesson79At3 (pens : List (Pen ℚ)) (mergedStart mergedStop : ℚ) : Bool :=
  let rawR71 := Rule71 .down pens 3
  let rawMain := segmentBreak .main .down (pens.take 3) (pens.drop 3)
  let combo := FM33.Combo.breakPure81 .down (pens.take 3) (pens.drop 3)
  let redOk := match reduceAfterAt .down pens 3 with
    | some (qs, extra) =>
      match qs with
      | g :: _ =>
        decide (extra = 2) &&
        decide (g.start.pivot.extreme = mergedStart ∧ g.stop.pivot.extreme = mergedStop) &&
        rule71After .down qs
      | [] => false
    | none => false
  let fwdOk := match cutForwardAfterAt .down pens 3 with
    | some (qs, extra) =>
      decide (extra = 2) && rule71After .down qs
    | none => false
  (!rawR71) && decide (rawMain = none) && decide (combo = some .noGap) && redOk && fwdOk

/-! ## B.4 第 79 课五组输入上的两种作用方式内核定理 -/

theorem lesson79_upper_reconcile_at3 :
    checkLesson79At3 q79_upper 4 9 = true := by decide +kernel

theorem lesson79_lower_reconcile_at3 :
    checkLesson79At3 q79_lower 2 7 = true := by decide +kernel

theorem lesson79_lower_mod_reconcile_at3 :
    checkLesson79At3 q79_lower_mod 2 7 = true := by decide +kernel

theorem lesson79_upper_nt1_reconcile_at3 :
    checkLesson79At3 q79_upper_nt1 4 9 = true := by decide +kernel

theorem lesson79_upper_nt2_reconcile_at3 :
    checkLesson79At3 q79_upper_nt2 8 18 = true := by decide +kernel

/-! ## B.3 反例一：并列起点破坏逆向（6 笔理论最短，0 次并入） -/

def v_tie_6 : List Int := [0, 1, 0, 2, 1, 2, 0]

theorem counterexample_tie_6_bare :
    let ps := FM33.Eval.fromDir .up v_tie_6
    ps.length = 6 ∧ FM33.Eval.loyal v_tie_6 ps = true ∧
    segmentBreak .main .up (ps.take 3) (ps.drop 3) = some .noGap ∧
    FM33.Combo.breakPure81 .up (ps.take 3) (ps.drop 3) = none ∧
    Rule71 .up ps 3 = true ∧
    (reduceAfterAt .up ps 3).map (fun p => (p.2, rule71After .up p.1)) = some (0, true) ∧
    (cutForwardAfterAt .up ps 3).map (fun p => (p.2, rule71After .up p.1)) = some (0, true) := by
  decide +kernel

theorem counterexample_tie_6_real :
    let ps := pensOfRat (toRatList v_tie_6)
    penSummaryRat ps = expectedSummaryRat .up (toRatList v_tie_6) ∧
    segmentBreak .main .up (ps.take 3) (ps.drop 3) = some .noGap ∧
    FM33.Combo.breakPure81 .up (ps.take 3) (ps.drop 3) = none ∧
    Rule71 .up ps 3 = true ∧
    (reduceAfterAt .up ps 3).map (fun p => (p.2, rule71After .up p.1)) = some (0, true) ∧
    (cutForwardAfterAt .up ps 3).map (fun p => (p.2, rule71After .up p.1)) = some (0, true) := by
  decide +kernel

/-! ## B.3 反例一补充：1 次首笔并入后遇并列破约化终点（8 笔，纯前向 `cutForward` 见证） -/

def v_absorb_tie_8 : List Int := [0, 2, 1, 4, 0, 3, 2, 4, 1]

theorem counterexample_absorb_tie_8_real :
    let ps := pensOfRat (toRatList v_absorb_tie_8)
    penSummaryRat ps = expectedSummaryRat .up (toRatList v_absorb_tie_8) ∧
    FM33.Combo.breakPure81 .up (ps.take 3) (ps.drop 3) = none ∧
    Rule71 .up ps 3 = false ∧
    (cutForwardAfterAt .up ps 3).map (fun p => (p.2, rule71After .up p.1, rule71AfterNoTie .up p.1)) =
      some (2, true, false) := by
  decide +kernel

/-! ## B.3 反例二：M4b 第二步确认笔并入 `sweep` 破坏正向（8 笔理论最短，完全无并列） -/

/-- 8 笔无并列链（价位 0 至 5）：首笔 `5→2`，确认笔 `4→0` 严格破 `2`，
但 `reduceB` 的 `sweep` 将 `4→0` 与内包笔 `3→2` 合并为 `4→2`，致使约化后 `Rule71` 为 `false`。 -/
def v_sweep_8 : List Int := [0, 2, 1, 5, 2, 4, 0, 3, 2]

/-- 8 笔严格无并列且不触边版：首笔 `7→3`，确认笔 `6→0` 吸收 `5→4` 后变 `6→4`，终点 `4` 严格高于 `3`。 -/
def v_sweep_strict_8 : List Int := [0, 3, 1, 7, 3, 6, 0, 5, 4]

theorem counterexample_sweep_8_bare :
    let ps := FM33.Eval.fromDir .up v_sweep_8
    ps.length = 8 ∧ FM33.Eval.loyal v_sweep_8 ps = true ∧
    FM33.Combo.breakPure81 .up (ps.take 3) (ps.drop 3) = some .noGap ∧
    (reduceAfterAt .up ps 3).map (fun p => (p.2, rule71After .up p.1)) = some (0, true) ∧
    (reduceBAfterAt .up ps 3).map (fun p => (p.2.1, p.2.2, rule71After .up p.1)) = some (0, 2, false) := by
  decide +kernel

theorem counterexample_sweep_8_real :
    let ps := pensOfRat (toRatList v_sweep_8)
    penSummaryRat ps = expectedSummaryRat .up (toRatList v_sweep_8) ∧
    FM33.Combo.breakPure81 .up (ps.take 3) (ps.drop 3) = some .noGap ∧
    (reduceAfterAt .up ps 3).map (fun p => (p.2, rule71After .up p.1)) = some (0, true) ∧
    (reduceBAfterAt .up ps 3).map (fun p => (p.2.1, p.2.2, rule71After .up p.1)) = some (0, 2, false) := by
  decide +kernel

theorem counterexample_sweep_strict_8_real :
    let ps := pensOfRat (toRatList v_sweep_strict_8)
    penSummaryRat ps = expectedSummaryRat .up (toRatList v_sweep_strict_8) ∧
    FM33.Combo.breakPure81 .up (ps.take 3) (ps.drop 3) = some .noGap ∧
    (reduceAfterAt .up ps 3).map (fun p => (p.2, rule71After .up p.1)) = some (0, true) ∧
    (reduceBAfterAt .up ps 3).map (fun p => (p.2.1, p.2.2, rule71After .up p.1)) = some (0, 2, false) := by
  decide +kernel

/-! ## B.3 多次首笔并入（2 次）加并列跳过后确认的正向见证 -/

/-- 12 笔真实链：首笔 `5→0` 经两次并入（`4→1`、`3→2`）缩为 `5→2`（`extra = 4`），
其后出现并列笔 `5→1` 被纯分型跳过，最终由 `4→1`（不并列）确认；
首笔约化后 `Rule71` 与 `Rule71NoTie` 均为 `true`。 -/
def v_multi_absorb_tie_12 : List Int := [0, 2, 1, 5, 0, 4, 1, 3, 2, 5, 1, 4, 1]

theorem witness_multi_absorb_and_tie_real :
    let ps := pensOfRat (toRatList v_multi_absorb_tie_12)
    penSummaryRat ps = expectedSummaryRat .up (toRatList v_multi_absorb_tie_12) ∧
    FM33.Combo.breakPure81 .up (ps.take 3) (ps.drop 3) = some .noGap ∧
    Rule71 .up ps 3 = false ∧
    (reduceAfterAt .up ps 3).map (fun p => (p.2, rule71After .up p.1, rule71AfterNoTie .up p.1)) =
      some (4, true, true) ∧
    (cutForwardAfterAt .up ps 3).map (fun p => (p.2, rule71After .up p.1, rule71AfterNoTie .up p.1)) =
      some (4, true, true) := by
  decide +kernel

end FM33.Reconcile7179.Witnesses
