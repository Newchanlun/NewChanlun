import ChanExplore.ComboHull
import ChanTest.ComboHullCases
import ChanTest.ClosedFixtures

namespace FM33.Table2474.ComboHullWitnesses

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
open FM33.Table2474 FM33.ComboHull FM33.Table2474.ComboHullCases

/-- 裸笔（`Int`）版已确认段摘要，用于与 `ComboHullEnum` 枚举见证直接对拍。 -/
structure BareHullSummary where
  origStart : Nat
  origEnd : Nat
  dir : Dir
  endedBy : Option SegTermKind
  redLo : Int
  redHi : Int
  actLo : Int
  actHi : Int
  deriving DecidableEq

def summarizeBare (ps : List (Pen Int)) : List (Option BareHullSummary) :=
  (traceHull ps 0).map fun h =>
    h.toSeg?.map fun actSeg =>
      let red := h.row.seg.toSeg.range
      let act := actSeg.range
      ⟨h.origStart, h.origEnd, h.row.seg.a.dir, h.row.seg.endedBy,
        red.lo, red.hi, act.lo, act.hi⟩

/-- 最短已确认段区间不等见证一（11 笔，价位 0 至 5，UP 方向字典序最小，经 `cutAt` 首笔并入失低点）。
顶点：`[0, 1, 0, 4, 0, 3, 2, 3, 1, 4, 2, 5]`。
`3→4`（`4→0`）与 `5→6`（`3→2`）合并为 `3→6`（`4→2`），丢失顶点 4 的低点 0；
随后 `8→9→10→11`（`1→4→2→5`）确认第二段 `3→8`（`down`, `N`），约化区间 `[1, 4]`、实际区间 `[0, 4]`。 -/
def v_hull_conf_11_up : List Int := [0, 1, 0, 4, 0, 3, 2, 3, 1, 4, 2, 5]

/-- 最短已确认段区间不等见证二（11 笔，价位 0 至 5，DN 方向字典序最小，经 `sweep` 确认笔并入失高点）。
顶点：`[2, 1, 2, 0, 3, 2, 5, 2, 4, 1, 2, 0]`。
`0→3` 在顶点 6 由 `5→6`（`2→5`）确认（无首笔并入），`sweep` 将确认笔 `2→5` 与内包笔 `2→4` 合并为 `5→8`（`2→4`），丢失顶点 6 的高点 5；
随后 `8→9→10→11`（`4→1→2→0`）确认第二段 `3→8`（`up`, `N`），约化区间 `[0, 4]`、实际区间 `[0, 5]`。 -/
def v_hull_conf_11_dn_sweep : List Int := [2, 1, 2, 0, 3, 2, 5, 2, 4, 1, 2, 0]

/-- 最短开放尾段区间不等见证（8 笔，价位 0 至 5，UP 方向字典序最小，仅作与已确认段对照）。
顶点：`[0, 1, 0, 3, 1, 2, 0, 2, 1]`。
已确认段 `0→3`（`up`, `N`）区间一致 `[0, 3]`；开放尾段 `3→8`（`down`, `O`）因 `sweep` 约化为 `[1, 3]`，实际区间 `[0, 3]`。 -/
def v_hull_open_8_up : List Int := [0, 1, 0, 3, 1, 2, 0, 2, 1]

theorem shortest_confirmed_hull_diff_11_up_bare :
    let ps := FM33.Eval.fromDir .up v_hull_conf_11_up
    FM33.Eval.loyal v_hull_conf_11_up ps = true ∧
    ps.length = 11 ∧
    summarizeBare ps =
      [some ⟨0, 3, .up,   some .noGap, 0, 4, 0, 4⟩,
       some ⟨3, 8, .down, some .noGap, 1, 4, 0, 4⟩,
       some ⟨8, 11, .up,  none,        1, 5, 1, 5⟩] := by decide +kernel

theorem shortest_confirmed_hull_diff_11_up_real :
    let ps := pensOfRat (toRatList v_hull_conf_11_up)
    penSummaryRat ps = expectedSummaryRat .up (toRatList v_hull_conf_11_up) ∧
    ps.length = 11 ∧
    confirmedHullSummaries ps =
      [some ⟨0, 3, .up,   .noGap, 0, 4, 0, 4, 0, 4, true, true⟩,
       some ⟨3, 8, .down, .noGap, 4, 1, 1, 4, 0, 4, true, false⟩] := by decide +kernel

theorem shortest_confirmed_hull_diff_11_dn_sweep_bare :
    let ps := FM33.Eval.fromDir .down v_hull_conf_11_dn_sweep
    FM33.Eval.loyal v_hull_conf_11_dn_sweep ps = true ∧
    ps.length = 11 ∧
    summarizeBare ps =
      [some ⟨0, 3, .down, some .noGap, 0, 2, 0, 2⟩,
       some ⟨3, 8, .up,   some .noGap, 0, 4, 0, 5⟩,
       some ⟨8, 11, .down, none,       0, 4, 0, 4⟩] := by decide +kernel

theorem shortest_confirmed_hull_diff_11_dn_sweep_real :
    let ps := pensOfRat (toRatList v_hull_conf_11_dn_sweep)
    penSummaryRat ps = expectedSummaryRat .down (toRatList v_hull_conf_11_dn_sweep) ∧
    ps.length = 11 ∧
    confirmedHullSummaries ps =
      [some ⟨0, 3, .down, .noGap, 2, 0, 0, 2, 0, 2, true, true⟩,
       some ⟨3, 8, .up,   .noGap, 0, 4, 0, 4, 0, 5, true, false⟩] := by decide +kernel

theorem shortest_open_hull_diff_8_up_bare :
    let ps := FM33.Eval.fromDir .up v_hull_open_8_up
    FM33.Eval.loyal v_hull_open_8_up ps = true ∧
    ps.length = 8 ∧
    summarizeBare ps =
      [some ⟨0, 3, .up,   some .noGap, 0, 3, 0, 3⟩,
       some ⟨3, 8, .down, none,        1, 3, 0, 3⟩] := by decide +kernel

theorem shortest_open_hull_diff_8_up_real :
    let ps := pensOfRat (toRatList v_hull_open_8_up)
    penSummaryRat ps = expectedSummaryRat .up (toRatList v_hull_open_8_up) ∧
    ps.length = 8 ∧
    confirmedHullSummaries ps =
      [some ⟨0, 3, .up, .noGap, 0, 3, 0, 3, 0, 3, true, true⟩] ∧
    allHullSummaries ps =
      [some ⟨0, 3, .up,   some .noGap, 0, 3, 0, 3, 0, 3, true, true⟩,
       some ⟨3, 8, .down, none,        3, 1, 1, 3, 0, 3, true, false⟩] := by decide +kernel

end FM33.Table2474.ComboHullWitnesses
