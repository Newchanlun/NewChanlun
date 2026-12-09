module

public import ChanLab.Proved.Tower.WiderConfirm

/-!
# 更宽确认条件的内核判例与前提必要性见证（#2634）

本模块以 `decide +kernel` 验证五组具体见证：
1. 最短严格更宽见证（4 段折线 `0, 2, 1, 4, 3`）：`confirmedRow = []` 而 `widerConfirmedRow = [3]`，
   `confirmedCuts = []` 而 `widerConfirmedCuts = [[0, 3]]`；
2. 13 段多块破冰见证（`2, 4, 3, 6, 5, 6, 3, 4, 3, 10, 9, 10, 7, 8`）：`confirmedRow = []` 而
   `widerConfirmedRow = [3, 6, 9, 12]`，`confirmedCuts = []` 而
   `widerConfirmedCuts = [[0, 3, 6, 9, 12], [0, 9]]`（整座两层规范塔全部获确认）；
3. 17 段三座分离中枢上升走势（`4, 0, 3, 2, 8, 7, 15, 11, 13, 12, 20, 18, 25, 21, 23, 22, 30, 28`）：
   `walkRow = [4, 14]`，`confirmedRow = []`，`widerConfirmedRow = []`（首块 4 段而非 3 段）；
4. 共端前提必要性反例：7 段严格方向交替 `AltSeq`，仅第 3、4 段不共端（跳空），前 4 段首块为 3，
   延长至 7 段后被途径二改写为 7；
5. 方向交替前提必要性反例：7 段全程相邻共端段列，仅第 3、4 段同向，前 4 段首块为 3，
   延长至 7 段后被途径二改写为 7。
-/

namespace ChanLab.Tower

open Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Proofs.CanonicalTower

@[expose] public section

/-- 辅助构造：由方向与闭区间构造自然数段。 -/
def mkWitnessSeg (d : Dir) (lo hi : Nat) (h : lo ≤ hi) : Seg Nat :=
  ⟨d, ⟨lo, hi, h⟩, ⟨0, 0, le_rfl⟩, lo, hi, ⟨le_rfl, h⟩, ⟨h, le_rfl⟩⟩

/-- 最短严格更宽见证（4 段折线 `0, 2, 1, 4, 3`）。 -/
def shortThreeStrictSeq : Zigzag Nat :=
  ⟨⟨prices [0, 2, 1, 4, 3], by decide +kernel⟩, by decide +kernel⟩

/-- 13 段多块破冰见证（`2, 4, 3, 6, 5, 6, 3, 4, 3, 10, 9, 10, 7, 8`）。 -/
def twoLevel13Zigzag : Zigzag Nat :=
  ⟨⟨prices [2, 4, 3, 6, 5, 6, 3, 4, 3, 10, 9, 10, 7, 8], by decide +kernel⟩, by decide +kernel⟩

/-- 17 段三座分离中枢上升走势（#2681 验收讨论例）。 -/
def rise17Zigzag : Zigzag Nat :=
  ⟨⟨prices [4, 0, 3, 2, 8, 7, 15, 11, 13, 12, 20, 18, 25, 21, 23, 22, 30, 28],
    by decide +kernel⟩, by decide +kernel⟩

/-- 共端前提必要性反例（7 段严格方向交替 `AltSeq`，仅第 3、4 段跳空不共端）。 -/
def noJoinAlt7Seq : AltSeq Nat :=
  ⟨[ mkWitnessSeg .down 0 20 (by omega),
     mkWitnessSeg .up 2 5 (by omega),
     mkWitnessSeg .down 2 5 (by omega),
     mkWitnessSeg .up 6 15 (by omega),
     mkWitnessSeg .down 10 15 (by omega),
     mkWitnessSeg .up 10 15 (by omega),
     mkWitnessSeg .down 10 15 (by omega) ], by decide +kernel⟩

/-- 方向交替前提必要性反例（7 段全程相邻共端，仅第 3、4 段同向上不交替）。 -/
def noAltJoin7List : List (Seg Nat) :=
  [ mkWitnessSeg .up 0 5 (by omega),
    mkWitnessSeg .down 2 5 (by omega),
    mkWitnessSeg .up 2 15 (by omega),
    mkWitnessSeg .up 15 16 (by omega),
    mkWitnessSeg .down 10 16 (by omega),
    mkWitnessSeg .up 10 16 (by omega),
    mkWitnessSeg .down 10 16 (by omega) ]

end

public section

/-- 严格更宽判例（4 段最短见证）：`confirmedRow` 与 `confirmedCuts` 均为空，
而 `widerConfirmedRow = [3]`、`widerConfirmedCuts = [[0, 3]]`。 -/
theorem widerConfirmed_strict_short4 :
    walkRow (carryNineRule CarryNineParams.default) 0 shortThreeStrictSeq.toAltSeq.items [] 0 = [3] ∧
    confirmedRow (carryNineRule CarryNineParams.default) 0 shortThreeStrictSeq.toAltSeq.items = [] ∧
    widerConfirmedRow 0 shortThreeStrictSeq.toAltSeq.items = [3] ∧
    confirmedCuts (carryNineRule CarryNineParams.default) .firstSegment shortThreeStrictSeq.toAltSeq = [] ∧
    widerConfirmedCuts .firstSegment shortThreeStrictSeq.toAltSeq = [[0, 3]] := by
  decide +kernel

/-- 严格更宽判例（13 段两层破冰见证）：原 `confirmedRow` 与 `confirmedCuts` 均因首块未确认而为空，
`widerConfirmedRow` 确认全部 4 个第 0 层切点 `[3, 6, 9, 12]`，
`widerConfirmedCuts` 进一步在第 1 层确认 `[0, 9]`，整座两层规范塔全部获确认。 -/
theorem widerConfirmed_strict_twoLevel13 :
    walkRow (carryNineRule CarryNineParams.default) 0 twoLevel13Zigzag.toAltSeq.items [] 0 =
      [3, 6, 9, 12] ∧
    confirmedRow (carryNineRule CarryNineParams.default) 0 twoLevel13Zigzag.toAltSeq.items = [] ∧
    widerConfirmedRow 0 twoLevel13Zigzag.toAltSeq.items = [3, 6, 9, 12] ∧
    confirmedCuts (carryNineRule CarryNineParams.default) .firstSegment twoLevel13Zigzag.toAltSeq = [] ∧
    widerConfirmedCuts .firstSegment twoLevel13Zigzag.toAltSeq = [[0, 3, 6, 9, 12], [0, 9]] := by
  decide +kernel

/-- 17 段三座分离中枢上升走势判例：首三段成核 `[2, 3]`，第 4 段 `[2, 8]` 触核延伸、
第 5 段 `[8, 7]` 才脱核，因此首块尾为 4 而非 3，`widerConfirmedRow` 仍为空。 -/
theorem widerConfirmed_rise17_empty :
    walkRow (carryNineRule CarryNineParams.default) 0 rise17Zigzag.toAltSeq.items [] 0 = [4, 14] ∧
    confirmedRow (carryNineRule CarryNineParams.default) 0 rise17Zigzag.toAltSeq.items = [] ∧
    widerConfirmedRow 0 rise17Zigzag.toAltSeq.items = [] ∧
    widerConfirmedCuts .firstSegment rise17Zigzag.toAltSeq = [] := by
  decide +kernel

/-- 前提必要性见证 1（去共端）：严格方向交替的 7 段 `AltSeq`，仅打破第 3、4 段共端时，
前 4 段首块为 3，延长到 7 段后被途径二改写为 7。 -/
theorem short3_needs_join_witness :
    walkRow (carryNineRule CarryNineParams.default) 0 (noJoinAlt7Seq.items.take 4) [] 0 = [3] ∧
    walkRow (carryNineRule CarryNineParams.default) 0 noJoinAlt7Seq.items [] 0 = [7] := by
  decide +kernel

/-- 前提必要性见证 2（去方向交替）：全程相邻共端的 7 段序列，仅打破第 3、4 段方向交替时，
前 4 段首块为 3，延长到 7 段后被途径二改写为 7。 -/
theorem short3_needs_alt_witness :
    (∀ p ∈ noAltJoin7List.zip noAltJoin7List.tail, p.1.zigEnd = p.2.zigStart) ∧
    walkRow (carryNineRule CarryNineParams.default) 0 (noAltJoin7List.take 4) [] 0 = [3] ∧
    walkRow (carryNineRule CarryNineParams.default) 0 noAltJoin7List [] 0 = [7] := by
  decide +kernel

end

end ChanLab.Tower
