module

public import ChanLab.Proved.Tower.SettledConfirm
public import ChanLab.Proved.Tower.WiderConfirmCases

/-!
# 后枢停延普通块确认条件的内核判例与前提必要性见证（#2634）

本模块以 `decide +kernel` 验证七组具体见证：
1. 17 段三座分离中枢上升走势（`rise17Zigzag`）：原 `confirmedRow` 与 `widerConfirmedRow` 均为空，
   新条件在首块尾 4 处生效后，连同其后已确认的升级块 14 一起释放整行：`settledConfirmedRow = [4, 14]`，
   `settledConfirmedCuts = [[0, 4, 14]]`；
2. 8 段最短严格更宽见证（`[1, 0, 1, 0, 5, 4, 5, 2, 3]`）：`widerConfirmedRow = []` 而
   `settledConfirmedRow = [4, 7]`，`widerConfirmedCuts = []` 而 `settledConfirmedCuts = [[0, 4, 7]]`；
3. 14 段两层破冰见证（`[1, 0, 1, 0, 5, 4, 5, 2, 3, 2, 10, 9, 10, 7, 8]`）：`widerConfirmedCuts = []`，
   而 `settledConfirmedCuts = [[0, 4, 7, 10, 13], [0, 10]]`，整座两层规范塔全部获确认；
4. 前提必要性见证 1（去后枢停延）：9 段折线 `[4, 0, 3, 2, 8, 7, 10, 8, 11, 4]` 的前 7 段已有后枢
   `4..7` 成核且当时未扩张，仅缺脱核段停延，前 7 段首块为 4，延长至 9 段后后枢继续延伸并扩张，
   被途径二改写为 9；
5. 前提必要性见证 2（去后枢成核）：同一折线前 5 段前枢已脱核且已确立第三类离开，仅无后枢成核，
   首块为 4，延长至 9 段后被改写为 9；
6. 前提必要性见证 3（去无扩张）：10 段折线 `[4, 0, 3, 2, 8, 7, 10, 8, 11, 4, 7]` 上后枢 `4..9`
   已被第 10 段脱核停延，仅与前枢存在扩张，规范行直接取升级块 `[9]` 而非 `[4]`；
7. 前提必要性见证 4（去前枢已有第三类离开）：8 段一般段列 `noDep8List` 的前 5 段中前枢 `0..4`
   已由第 5 段脱核，但因第 5 段方向与前枢离开方向相同而无第三类离开（`departureIndex? = none`），
   前 5 段首块为 4，延长至 8 段后出现离开并经途径二改写为 8。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order Chan.Proofs.CanonicalTower

@[expose] public section

/-- 8 段最短严格更宽见证（`1, 0, 1, 0, 5, 4, 5, 2, 3`）。 -/
def settledStrict8Zigzag : Zigzag Nat :=
  ⟨⟨prices [1, 0, 1, 0, 5, 4, 5, 2, 3], by decide +kernel⟩, by decide +kernel⟩

/-- 14 段两层破冰见证（`1, 0, 1, 0, 5, 4, 5, 2, 3, 2, 10, 9, 10, 7, 8`）。 -/
def settledTwoLevel14Zigzag : Zigzag Nat :=
  ⟨⟨prices [1, 0, 1, 0, 5, 4, 5, 2, 3, 2, 10, 9, 10, 7, 8], by decide +kernel⟩, by decide +kernel⟩

/-- 后枢停延与后枢成核必要性见证（9 段折线 `4, 0, 3, 2, 8, 7, 10, 8, 11, 4`）。 -/
def nextNotStopped9Zigzag : Zigzag Nat :=
  ⟨⟨prices [4, 0, 3, 2, 8, 7, 10, 8, 11, 4], by decide +kernel⟩, by decide +kernel⟩

/-- 无扩张前提必要性见证（10 段折线 `4, 0, 3, 2, 8, 7, 10, 8, 11, 4, 7`）。 -/
def expandedStopped10Zigzag : Zigzag Nat :=
  ⟨⟨prices [4, 0, 3, 2, 8, 7, 10, 8, 11, 4, 7], by decide +kernel⟩, by decide +kernel⟩

/-- 第三类离开前提必要性见证（8 段一般段列，前 5 段无第三类离开而首块为 4，延长至 8 段改写为 8）。 -/
def noDep8List : List (Seg Nat) :=
  [ mkWitnessSeg .down 0 4 (by omega),
    mkWitnessSeg .up 0 3 (by omega),
    mkWitnessSeg .down 2 3 (by omega),
    mkWitnessSeg .up 2 8 (by omega),
    mkWitnessSeg .up 7 8 (by omega),
    mkWitnessSeg .down 7 8 (by omega),
    mkWitnessSeg .down 4 7 (by omega),
    mkWitnessSeg .up 6 7 (by omega) ]

end

public section

/-- 17 段上升走势判例：原 `confirmedRow` 与 `widerConfirmedRow` 均为空，
`isSettledOrdinary` 在首块尾 4 处生效，新行 `settledConfirmedRow = [4, 14]` 与规范行完全重合，
整塔 `settledConfirmedCuts = [[0, 4, 14]]`。 -/
theorem settledConfirmed_rise17 :
    walkRow (carryNineRule CarryNineParams.default) 0 rise17Zigzag.toAltSeq.items [] 0 = [4, 14] ∧
    confirmedRow (carryNineRule CarryNineParams.default) 0 rise17Zigzag.toAltSeq.items = [] ∧
    widerConfirmedRow 0 rise17Zigzag.toAltSeq.items = [] ∧
    isSettledOrdinary rise17Zigzag.toAltSeq.items 0 4 = true ∧
    settledConfirmedRow 0 rise17Zigzag.toAltSeq.items = [4, 14] ∧
    settledConfirmedCuts .firstSegment rise17Zigzag.toAltSeq = [[0, 4, 14]] := by
  decide +kernel

/-- 8 段最短严格更宽判例：`widerConfirmedRow` 与 `widerConfirmedCuts` 均为空，
而 `settledConfirmedRow = [4, 7]`、`settledConfirmedCuts = [[0, 4, 7]]`。 -/
theorem settledConfirmed_strict_short8 :
    walkRow (carryNineRule CarryNineParams.default) 0 settledStrict8Zigzag.toAltSeq.items [] 0 =
      [4, 7] ∧
    confirmedRow (carryNineRule CarryNineParams.default) 0 settledStrict8Zigzag.toAltSeq.items = [] ∧
    widerConfirmedRow 0 settledStrict8Zigzag.toAltSeq.items = [] ∧
    isSettledOrdinary settledStrict8Zigzag.toAltSeq.items 0 4 = true ∧
    settledConfirmedRow 0 settledStrict8Zigzag.toAltSeq.items = [4, 7] ∧
    widerConfirmedCuts .firstSegment settledStrict8Zigzag.toAltSeq = [] ∧
    settledConfirmedCuts .firstSegment settledStrict8Zigzag.toAltSeq = [[0, 4, 7]] := by
  decide +kernel

/-- 14 段两层破冰判例：`widerConfirmedRow` 与 `widerConfirmedCuts` 均因首块为 4 段而为空，
`settledConfirmedRow = [4, 7, 10, 13]` 释放全部第 0 层切点，
`settledConfirmedCuts = [[0, 4, 7, 10, 13], [0, 10]]` 进一步确认第 1 层整座规范塔。 -/
theorem settledConfirmed_strict_twoLevel14 :
    walkRow (carryNineRule CarryNineParams.default) 0 settledTwoLevel14Zigzag.toAltSeq.items [] 0 =
      [4, 7, 10, 13] ∧
    widerConfirmedRow 0 settledTwoLevel14Zigzag.toAltSeq.items = [] ∧
    settledConfirmedRow 0 settledTwoLevel14Zigzag.toAltSeq.items = [4, 7, 10, 13] ∧
    widerConfirmedCuts .firstSegment settledTwoLevel14Zigzag.toAltSeq = [] ∧
    settledConfirmedCuts .firstSegment settledTwoLevel14Zigzag.toAltSeq =
      [[0, 4, 7, 10, 13], [0, 10]] ∧
    canonicalCuts (carryNineRule CarryNineParams.default) .firstSegment
      settledTwoLevel14Zigzag.toAltSeq = [[0, 4, 7, 10, 13], [0, 10]] := by
  decide +kernel

/-- 前提必要性见证 1（去后枢停延）：9 段折线的前 7 段上，前枢 `0..4` 已脱核并确立离开，
首个后枢 `4..7` 已成核且在当时与前枢无扩张，仅缺少后枢后的脱核停延段；
前 7 段规范首块为 4，延长至 9 段后后枢继续延伸并扩张，首块被途径二改写为 9。 -/
theorem settled_needs_next_stopped_witness :
    let xs7 := nextNotStopped9Zigzag.toAltSeq.items.take 7
    let xs9 := nextNotStopped9Zigzag.toAltSeq.items
    firstSeedFrom xs7 4 = some 4 ∧
    (match Center.window? xs7 0 4, Center.window? xs7 4 7 with
     | some z0, some z1 => !expandsWith z0 z1
     | _, _ => false) = true ∧
    xs7[7]? = none ∧
    isSettledOrdinary xs7 0 4 = false ∧
    walkRow (carryNineRule CarryNineParams.default) 0 xs7 [] 0 = [4] ∧
    walkRow (carryNineRule CarryNineParams.default) 0 xs9 [] 0 = [9] := by
  decide +kernel

/-- 前提必要性见证 2（去后枢成核）：9 段折线的前 5 段上前枢已脱核且已确立离开，
但尚无后枢成核（`firstSeedFrom xs5 4 = none`）；前 5 段首块为 4，延长至 9 段后被改写为 9。 -/
theorem settled_needs_next_seeded_witness :
    let xs5 := nextNotStopped9Zigzag.toAltSeq.items.take 5
    let xs9 := nextNotStopped9Zigzag.toAltSeq.items
    firstSeedFrom xs5 4 = none ∧
    isSettledOrdinary xs5 0 4 = false ∧
    walkRow (carryNineRule CarryNineParams.default) 0 xs5 [] 0 = [4] ∧
    walkRow (carryNineRule CarryNineParams.default) 0 xs9 [] 0 = [9] := by
  decide +kernel

/-- 前提必要性见证 3（去无扩张）：10 段折线上前枢 `0..4` 已脱核并确立离开，
首个后枢 `4..9` 已被第 10 段脱核停延，但后枢窗口 `4..9` 与前枢发生扩张；
此时规范行取升级块 `[9]` 而非普通块 `[4]`。 -/
theorem settled_needs_no_expansion_witness :
    let xs10 := expandedStopped10Zigzag.toAltSeq.items
    firstSeedFrom xs10 4 = some 4 ∧
    extRun xs10 4 = 5 ∧
    (match Center.window? xs10 4 9, xs10[9]? with
     | some z1, some lv => decide (¬ z1.extendsWith lv)
     | _, _ => false) = true ∧
    (match Center.window? xs10 0 4, Center.window? xs10 4 9 with
     | some z0, some z1 => expandsWith z0 z1
     | _, _ => false) = true ∧
    isSettledOrdinary xs10 0 4 = false ∧
    walkRow (carryNineRule CarryNineParams.default) 0 xs10 [] 0 = [9] := by
  decide +kernel

/-- 前提必要性见证 4（去第三类离开）：8 段一般段列的前 5 段上前枢 `0..4` 已脱核，
但因第 5 段方向不构成回试而尚无第三类离开（`departureIndex? = none`）；
前 5 段首块为 4，延长至 8 段后补出回试与扩张后枢，首块被改写为 8。 -/
theorem settled_needs_departure_witness :
    let xs5 := noDep8List.take 5
    (match Center.window? xs5 0 4, xs5[4]? with
     | some z0, some lv =>
       decide (¬ z0.extendsWith lv) &&
         (z0.departureIndex? .up xs5 <|> z0.departureIndex? .down xs5).isNone
     | _, _ => false) = true ∧
    isSettledOrdinary xs5 0 4 = false ∧
    walkRow (carryNineRule CarryNineParams.default) 0 xs5 [] 0 = [4] ∧
    walkRow (carryNineRule CarryNineParams.default) 0 noDep8List [] 0 = [8] := by
  decide +kernel

end

end ChanLab.Tower
