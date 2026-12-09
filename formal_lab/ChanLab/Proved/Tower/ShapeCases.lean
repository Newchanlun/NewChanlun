module

public import ChanLab.Proved.Tower.LiveTail
public import ChanLab.Proved.Tower.WiderConfirmCases

/-!
# 块形状上界与末段延伸刻画的内核判例与紧性见证（#2634）

本模块以 `decide +kernel`（及末段延伸几何核验）给出七组具体见证：
1. `ordinaryLen9Zigzag`：共端交替 `Zigzag` 上普通块达到紧上界 `j - i = 9`（`seed = 1, j = 9, carryScore = some 0`）；
2. `ordinaryLen10NonJoinAlt`：非共端 `AltSeq` 上存在普通九段封顶块 `j - i = 10`（`nineAt = false, carryScore = some 0`），
   说明共端性正是把普通块上界从 10 收紧到 9 的决定性前提；
3. `upgradeLen19Zigzag`：共端交替 `Zigzag` 上升级块达到紧上界 `L = 19`（`seed = 1, winners = [19], carryScore = some 2`）；
4. `liveSurvivingPullback7Zigzag`：`liveConfirmedRow` 严格宽于 `settledConfirmedRow 0 xs.dropLast` 的最短途径二升级见证；
5. `liveRevokedShort3Witness`：#2693 验收者 4 段例（`[0, 2, 1, 4, 3]` 延伸至 `[0, 2, 1, 4, 1]`），`isShortThreeBreak` 被末段延伸撤销；
6. `liveRevokedSettledOrd8Witness`：8 段 `isSettledOrdinary` 例（`[1, 0, 1, 0, 5, 4, 5, 2, 3]` 延伸至末段高点 6），确认状态被末段延伸撤销；
7. `liveRevokedPullback14Witness`：14 段途径二升级例（末段前 9 段 `4..13` 成核，末段 `49→48` 延伸至 `49→47` 后触发 `extRun = 10` 破坏 `blockExtWithin 9`），`isLiveSafeExtra` 准确拦截该切点。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower

@[expose] public section

/-- 10 段 `Zigzag`：首成核于 1、8 段中枢于 9 处脱核，普通块长达到 `Zigzag` 紧上界 9。 -/
def ordinaryLen9Zigzag : Zigzag Nat :=
  ⟨⟨prices [4, 5, 0, 3, 1, 3, 1, 3, 1, 9, 6], by decide +kernel⟩, by decide +kernel⟩

/-- 10 段非共端 `AltSeq`：首成核于 1、1..10 九段均触核 `[2, 5]`，但 `4..7` 与 `7..10` 凸包不交（`nineAt = false`），
给出块长 10 的普通九段封顶块。 -/
def ordinaryLen10NonJoinAlt : AltSeq Nat :=
  ⟨[ mkWitnessSeg .up 10 11 (by omega),
     mkWitnessSeg .down 0 6 (by omega),
     mkWitnessSeg .up 2 5 (by omega),
     mkWitnessSeg .down 2 5 (by omega),
     mkWitnessSeg .up 5 8 (by omega),
     mkWitnessSeg .down 5 8 (by omega),
     mkWitnessSeg .up 5 8 (by omega),
     mkWitnessSeg .down 0 2 (by omega),
     mkWitnessSeg .up 0 2 (by omega),
     mkWitnessSeg .down 0 2 (by omega) ], by decide +kernel⟩

/-- 19 段 `Zigzag`：升级块长达到紧上界 `L = 19` 且为唯一占优评分 2 块。
（`seed = 1`，前枢 8 段 `1..9`，离开 `k = 8`，后枢 `n = 10` 长 9 段 `10..19`，末段第 9 段首次触发扩张）。 -/
def upgradeLen19Zigzag : Zigzag Nat :=
  ⟨⟨prices [4, 5, 0, 3, 1, 3, 1, 3, 1, 9, 6, 12, 10, 12, 10, 12, 10, 12, 5, 11],
    by decide +kernel⟩, by decide +kernel⟩

/-- 7 段 `Zigzag`：末段触发途径二升级且无 9 段前序中枢，`liveConfirmedRow` 安全确认 `[7]`。 -/
def liveSurvivingPullback7Zigzag : Zigzag Nat :=
  ⟨⟨prices [0, 5, 2, 3, 0, 1, 0, 4], by decide +kernel⟩, by decide +kernel⟩

/-- 4 段末段延伸后（`[0, 2, 1, 4, 3]` 的末段 `4→3` 延伸到 `4→1`）。 -/
def shortThreeExt4Zigzag : Zigzag Nat :=
  ⟨⟨prices [0, 2, 1, 4, 1], by decide +kernel⟩, by decide +kernel⟩

/-- 8 段 `isSettledOrdinary` 末段延伸原序列与延伸后序列。 -/
def settledRevoke8Orig : Zigzag Nat :=
  ⟨⟨prices [1, 0, 1, 0, 5, 4, 5, 2, 3], by decide +kernel⟩, by decide +kernel⟩

def settledRevoke8Ext : Zigzag Nat :=
  ⟨⟨prices [1, 0, 1, 0, 5, 4, 5, 2, 6], by decide +kernel⟩, by decide +kernel⟩

/-- 14 段途径二升级被末段延伸撤销的原序列与延伸后序列（末段 `49→48` 推远到 `49→47`）。 -/
def pullbackRevoke14Orig : Zigzag Nat :=
  ⟨⟨prices [32, 39, 37, 44, 40, 47, 41, 47, 41, 45, 44, 50, 46, 49, 48],
    by decide +kernel⟩, by decide +kernel⟩

def pullbackRevoke14Ext : Zigzag Nat :=
  ⟨⟨prices [32, 39, 37, 44, 40, 47, 41, 47, 41, 45, 44, 50, 46, 49, 47],
    by decide +kernel⟩, by decide +kernel⟩

end

public section

/-- 猜想 1 紧性见证：`Zigzag` 上普通块长达到紧上界 9。 -/
theorem ordinary_len9_zigzag_witness :
    firstSeedFrom ordinaryLen9Zigzag.toAltSeq.items 0 = some 1 ∧
    winners (carryNineRule CarryNineParams.default) 0 ordinaryLen9Zigzag.toAltSeq.items [] 0 = [9] ∧
    carryScore CarryNineParams.default ordinaryLen9Zigzag.toAltSeq.items [] 0 9 = some 0 := by
  decide +kernel

/-- 猜想 1 对比见证：非共端 `AltSeq` 上存在块长 10 的普通九段封顶块（`nineAt = false`）。 -/
theorem ordinary_len10_nonjoin_witness :
    firstSeedFrom ordinaryLen10NonJoinAlt.items 0 = some 1 ∧
    (Center.window? ordinaryLen10NonJoinAlt.items 1 10).isSome = true ∧
    nineAt ordinaryLen10NonJoinAlt.items 1 = false ∧
    winners (carryNineRule CarryNineParams.default) 0 ordinaryLen10NonJoinAlt.items [] 0 = [10] ∧
    carryScore CarryNineParams.default ordinaryLen10NonJoinAlt.items [] 0 10 = some 0 := by
  decide +kernel

/-- 猜想 1 紧性见证：`Zigzag` 上升级块长达到紧上界 `L = 19`（唯一占优评分 2），
且 `liveConfirmedRow` 已安全确认 `[19]`。 -/
theorem upgrade_len19_zigzag_witness :
    firstSeedFrom upgradeLen19Zigzag.toAltSeq.items 0 = some 1 ∧
    winners (carryNineRule CarryNineParams.default) 0 upgradeLen19Zigzag.toAltSeq.items [] 0 = [19] ∧
    carryScore CarryNineParams.default upgradeLen19Zigzag.toAltSeq.items [] 0 19 = some 2 ∧
    settledConfirmedRow 0 upgradeLen19Zigzag.toAltSeq.items.dropLast = [] ∧
    liveConfirmedRow 0 upgradeLen19Zigzag.toAltSeq.items = [19] := by
  decide +kernel

/-- 猜想 4 (c) 严格更宽见证：`liveConfirmedRow` 安全保留末段途径二升级切点 `[7]`，
而去末段 `settledConfirmedRow 0 xs.dropLast` 为空。 -/
theorem liveConfirmed_strict_pullback7_witness :
    settledConfirmedRow 0 liveSurvivingPullback7Zigzag.toAltSeq.items.dropLast = [] ∧
    liveConfirmedRow 0 liveSurvivingPullback7Zigzag.toAltSeq.items = [7] ∧
    settledConfirmedRow 0 liveSurvivingPullback7Zigzag.toAltSeq.items = [7] := by
  decide +kernel

/-- 猜想 4 撤销见证 1（3 段脱核）：`[0, 2, 1, 4, 3]` 末段推远至 `[0, 2, 1, 4, 1]`，
`settledConfirmedRow` 从 `[3]` 撤销为 `[]`，而 `liveConfirmedRow` 提前拦截输出 `[]`。 -/
theorem live_revoked_short3_witness :
    ExtendsLastSeg shortThreeStrictSeq.toAltSeq.items shortThreeExt4Zigzag.toAltSeq.items ∧
    settledConfirmedRow 0 shortThreeStrictSeq.toAltSeq.items = [3] ∧
    liveConfirmedRow 0 shortThreeStrictSeq.toAltSeq.items = [] ∧
    walkRow (carryNineRule CarryNineParams.default) 0 shortThreeExt4Zigzag.toAltSeq.items [] 0 = [] ∧
    settledConfirmedRow 0 shortThreeExt4Zigzag.toAltSeq.items = [] := by
  refine ⟨⟨shortThreeStrictSeq.toAltSeq.items.dropLast,
    shortThreeStrictSeq.toAltSeq.items[3]'(by decide +kernel),
    shortThreeExt4Zigzag.toAltSeq.items[3]'(by decide +kernel),
    by decide +kernel, by decide +kernel,
    by unfold ExtendsSeg; decide +kernel⟩, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 猜想 4 撤销见证 2（后枢停延普通块）：8 段 `isSettledOrdinary` 末段延伸后被撤销。 -/
theorem live_revoked_settledOrd8_witness :
    ExtendsLastSeg settledRevoke8Orig.toAltSeq.items settledRevoke8Ext.toAltSeq.items ∧
    settledConfirmedRow 0 settledRevoke8Orig.toAltSeq.items = [4, 7] ∧
    liveConfirmedRow 0 settledRevoke8Orig.toAltSeq.items = [] ∧
    settledConfirmedRow 0 settledRevoke8Ext.toAltSeq.items = [] := by
  refine ⟨⟨settledRevoke8Orig.toAltSeq.items.dropLast,
    settledRevoke8Orig.toAltSeq.items[7]'(by decide +kernel),
    settledRevoke8Ext.toAltSeq.items[7]'(by decide +kernel),
    by decide +kernel, by decide +kernel,
    by unfold ExtendsSeg; decide +kernel⟩, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- 猜想 4 撤销见证 3（途径二升级遇 9 段前序中枢）：14 段序列在 `4..13` 成 9 段中枢，
末段 `49→48` 推远至 `49→47` 后触发 `extRun = 10` 破坏 `blockExtWithin 9`，
切点 14 在 `walkRow` 与 `settledConfirmedRow` 上均被撤销；`liveConfirmedRow` 准确拦截只输出 `[3]`。 -/
theorem live_revoked_pullback14_witness :
    ExtendsLastSeg pullbackRevoke14Orig.toAltSeq.items pullbackRevoke14Ext.toAltSeq.items ∧
    (Center.window? pullbackRevoke14Orig.toAltSeq.items 4 13).isSome = true ∧
    settledConfirmedRow 0 pullbackRevoke14Orig.toAltSeq.items.dropLast = [3] ∧
    settledConfirmedRow 0 pullbackRevoke14Orig.toAltSeq.items = [3, 14] ∧
    liveConfirmedRow 0 pullbackRevoke14Orig.toAltSeq.items = [3] ∧
    walkRow (carryNineRule CarryNineParams.default) 0 pullbackRevoke14Ext.toAltSeq.items [] 0 = [3, 11] ∧
    settledConfirmedRow 0 pullbackRevoke14Ext.toAltSeq.items = [3] := by
  refine ⟨⟨pullbackRevoke14Orig.toAltSeq.items.dropLast,
    pullbackRevoke14Orig.toAltSeq.items[13]'(by decide +kernel),
    pullbackRevoke14Ext.toAltSeq.items[13]'(by decide +kernel),
    by decide +kernel, by decide +kernel,
    by unfold ExtendsSeg; decide +kernel⟩, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end

end ChanLab.Tower
