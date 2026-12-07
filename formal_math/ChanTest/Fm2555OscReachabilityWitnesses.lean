module

public import Chan.Defs.Level.SameLevel
public import Chan.Defs.Level.SameLevelSearchLead
public import Chan.Defs.Level.CarryNine
public import Chan.Defs.Level.NoCap
public import Chan.Defs.Level.CleanSplit
public import Chan.Defs.Level.Canonical
public import Chan.Defs.Alt.Zigzag
public import ChanTest.Fm2555StructureWitnesses

/-!
# 震荡买卖点逐规则可达性见证（规范塔的深度 1 分解，#2555，Refs #2570）

本模块收纳票 #2555 研究稿 `Reachability.lean` 与独审补证 `Delegate.lean` 中，
主干五族块规则在规范塔的深度 1 分解上因触边段读法不同而翻转震荡买卖点的全部五条见证：

1. `ChanTest.Fm2555OscReachabilityWitnesses.sameLevel0_osc_flat_9segs`：
   `sameLevelRule 0 noCapRule` 的 9 段平端折线规范塔（该规则深度 1 合法塔有效段起收恒等，见
   `Chan.Proofs.DirectionReadersReachability.sameLevel0_open_eq_close`；
   本例翻转起收与净价，配对 9 段下界 `Chan.Proofs.DirectionReadersStructure.min_base_len_oscillation_nine`）。
2. `ChanTest.Fm2555OscReachabilityWitnesses.noCap_osc_13segs`：
   `noCapRule` 的 13 段折线规范塔，买侧起笔为假、收笔与净价为真。
3. `ChanTest.Fm2555OscReachabilityWitnesses.sameLevelSearchLead0_osc_10segs`：
   `sameLevelSearchLeadRule 0 noCapRule` 的 10 段折线规范塔，买侧起笔为假、收笔与净价为真
   （配对 10 段下界 `Chan.Proofs.DirectionReadersStructure.min_base_len_oscillation_open_ne_close`；
   所用 10 段折线与规范塔同 `ChanTest.Closeout2320Witnesses.oscillationBuy_flip_reachable` 及
   `ChanTest.Closeout2320Witnesses.oscillationTower_canonical_valid`，此处对接 #2555 候选读取器接口
   并供 `ChanTest.Fm2555MatrixAndExtraWitnesses` 矩阵核对）。
4. `ChanTest.Fm2555OscReachabilityWitnesses.carryNine_all8_and_cleanSplit_osc_reachable`：
   `carryNineRule` 全部八组参数与 `cleanSplitRule` 的逐组规范塔深度 1 分解见证（第 1 至 7 组及
   `cleanSplitRule` 为买侧假真真，第 8 组为卖侧真假真）。
5. `ChanTest.Fm2555OscReachabilityWitnesses.sameLevelSearchLead1_delegate_osc_11segs`（来源独审 `Delegate.lean`）：
   `sameLevelSearchLeadRule 1` 取具体子规则 `carryNineRule CarryNineParams.default` 的 11 段规范塔见证，
   买侧起笔为假、收笔与净价为真（该见证说明存在具体子规则可达，不声称对任意出偶块子规则均成立）。

上述见证均只记录各候选读法在同一规范塔分解上的真值差异，不判定对错；触边段读法原文未定，并列登记。
-/

@[expose] public section

namespace ChanTest.Fm2555OscReachabilityWitnesses

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.DirectionReadersDefs ChanTest.Fm2555StructureWitnesses

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-! ### 1. `sameLevelRule 0 noCapRule`（9 段平端折线） -/

def ruleSL0 : BlockRule.{0} := sameLevelRule 0 noCapRule
def pathSL0Flat : List Int := [20, 14, 18, 12, 18, 10, 12, 10, 16, 12]
def baseSL0Flat : AltSeq Int := ⟨segsOfPathInt pathSL0Flat, by decide⟩
def zigSL0Flat : Zigzag Int := ⟨baseSL0Flat, by decide⟩
def rowSL0Flat : CutChain baseSL0Flat.items.length := ⟨[0, 3, 6, 9], by decide, by decide, by decide⟩
def towerSL0Flat : LevelTower ruleSL0 .firstSegment baseSL0Flat := ⟨⟨[rowSL0Flat], by decide⟩, by decide, by decide⟩
def decompSL0Flat : Decomposition Int :=
  (mkOscDecomp ruleSL0 baseSL0Flat towerSL0Flat (by decide) (by decide)).get (by decide)

/-- 来源研究稿 `Research2555/Reachability.lean`（`sameLevel0_osc_flat_9segs`）。
在 `sameLevelRule 0 noCapRule` 的 9 段平端规范塔上，第 2 粗段起笔与收笔均为 `.down`、净价为 `none`，
买侧 `cut = 3` 处起笔与收笔为 `true`，净价为 `false`。 -/
theorem sameLevel0_osc_flat_9segs :
    baseSL0Flat.items.length = 9 ∧
    ValidDecomp towerSL0Flat = true ∧ IsCanonical towerSL0Flat = true ∧
    readOpen decompSL0Flat 2 = some .down ∧ readClose decompSL0Flat 2 = some .down ∧
    readPrice decompSL0Flat 2 = none ∧
    oscillationPoint_open decompSL0Flat .up 3 = true ∧
    oscillationPoint_close decompSL0Flat .up 3 = true ∧
    oscillationPoint_price decompSL0Flat .up 3 = false := by decide

/-! ### 2. `noCapRule`（13 段折线） -/

def ruleNoCap0 : BlockRule.{0} := noCapRule
def pathNoCap : List Int := [10, 20, 12, 18, 5, 11, 7, 10, 5, 6, 4, 12, 3, 4]
def baseNoCap : AltSeq Int := ⟨segsOfPathInt pathNoCap, by decide⟩
def zigNoCap : Zigzag Int := ⟨baseNoCap, by decide⟩
def rowNoCap : CutChain baseNoCap.items.length := ⟨[0, 4, 8, 12], by decide, by decide, by decide⟩
def towerNoCap : LevelTower ruleNoCap0 .firstSegment baseNoCap := ⟨⟨[rowNoCap], by decide⟩, by decide, by decide⟩
def decompNoCap : Decomposition Int :=
  (mkOscDecomp ruleNoCap0 baseNoCap towerNoCap (by decide) (by decide)).get (by decide)

/-- 来源研究稿 `Research2555/Reachability.lean`（`noCap_osc_13segs`）。
在 `noCapRule` 的 13 段规范塔上，第 2 粗段起笔为 `.up`、收笔与净价均为 `.down`，
买侧 `cut = 3` 处起笔为 `false`，收笔与净价为 `true`。 -/
theorem noCap_osc_13segs :
    baseNoCap.items.length = 13 ∧
    ValidDecomp towerNoCap = true ∧ IsCanonical towerNoCap = true ∧
    readOpen decompNoCap 2 = some .up ∧ readClose decompNoCap 2 = some .down ∧
    readPrice decompNoCap 2 = some .down ∧
    oscillationPoint_open decompNoCap .up 3 = false ∧
    oscillationPoint_close decompNoCap .up 3 = true ∧
    oscillationPoint_price decompNoCap .up 3 = true := by decide

/-! ### 3. `carryNineRule` 八组参数、`cleanSplitRule` 与 `sameLevelSearchLeadRule 0` -/

def pathCB : List Int := [10, 18, 14, 22, 20, 21, 10, 16, 12, 15, 6, 8]
def baseCB : AltSeq Int := ⟨segsOfPathInt pathCB, by decide⟩
def zigCB : Zigzag Int := ⟨baseCB, by decide⟩
def rowCB : CutChain baseCB.items.length := ⟨[0, 3, 6, 10], by decide, by decide, by decide⟩

def rCN_cb_may_t : BlockRule.{0} := carryNineRule ⟨.coreBroken, .afterNine, .mayIncludeFirst, true⟩
def rCN_cb_may_f : BlockRule.{0} := carryNineRule ⟨.coreBroken, .afterNine, .mayIncludeFirst, false⟩
def rClean0 : BlockRule.{0} := cleanSplitRule

def tCN_cb_may_t : LevelTower rCN_cb_may_t .firstSegment baseCB := ⟨⟨[rowCB], by decide⟩, by decide, by decide⟩
def tCN_cb_may_f : LevelTower rCN_cb_may_f .firstSegment baseCB := ⟨⟨[rowCB], by decide⟩, by decide, by decide⟩
def tClean_osc : LevelTower rClean0 .firstSegment baseCB := ⟨⟨[rowCB], by decide⟩, by decide, by decide⟩

def dCN_cb_may_t := (mkOscDecomp rCN_cb_may_t baseCB tCN_cb_may_t (by decide) (by decide)).get (by decide)
def dCN_cb_may_f := (mkOscDecomp rCN_cb_may_f baseCB tCN_cb_may_f (by decide) (by decide)).get (by decide)
def dClean_osc := (mkOscDecomp rClean0 baseCB tClean_osc (by decide) (by decide)).get (by decide)

def pathReq : List Int := [15, 22, 14, 18, 10, 13, 11, 20, 8, 10, 9, 15, 5, 6]
def baseReq : AltSeq Int := ⟨segsOfPathInt pathReq, by decide⟩
def zigReq : Zigzag Int := ⟨baseReq, by decide⟩
def rowReq : CutChain baseReq.items.length := ⟨[0, 4, 8, 12], by decide, by decide, by decide⟩

def rCN_cb_req_t : BlockRule.{0} := carryNineRule ⟨.coreBroken, .afterNine, .requireEntry, true⟩
def rCN_cb_req_f : BlockRule.{0} := carryNineRule ⟨.coreBroken, .afterNine, .requireEntry, false⟩
def rCN_sd_req_t : BlockRule.{0} := carryNineRule ⟨.seeded, .afterNine, .requireEntry, true⟩
def rCN_sd_req_f : BlockRule.{0} := carryNineRule ⟨.seeded, .afterNine, .requireEntry, false⟩

def tCN_cb_req_t : LevelTower rCN_cb_req_t .firstSegment baseReq := ⟨⟨[rowReq], by decide⟩, by decide, by decide⟩
def tCN_cb_req_f : LevelTower rCN_cb_req_f .firstSegment baseReq := ⟨⟨[rowReq], by decide⟩, by decide, by decide⟩
def tCN_sd_req_t : LevelTower rCN_sd_req_t .firstSegment baseReq := ⟨⟨[rowReq], by decide⟩, by decide, by decide⟩
def tCN_sd_req_f : LevelTower rCN_sd_req_f .firstSegment baseReq := ⟨⟨[rowReq], by decide⟩, by decide, by decide⟩

def dCN_cb_req_t := (mkOscDecomp rCN_cb_req_t baseReq tCN_cb_req_t (by decide) (by decide)).get (by decide)
def dCN_cb_req_f := (mkOscDecomp rCN_cb_req_f baseReq tCN_cb_req_f (by decide) (by decide)).get (by decide)
def dCN_sd_req_t := (mkOscDecomp rCN_sd_req_t baseReq tCN_sd_req_t (by decide) (by decide)).get (by decide)
def dCN_sd_req_f := (mkOscDecomp rCN_sd_req_f baseReq tCN_sd_req_f (by decide) (by decide)).get (by decide)

def pathSdMayT : List Int := [10, 20, 10, 20, 10, 20, 10, 12, 5, 8, 4]
def baseSdMayT : AltSeq Int := ⟨segsOfPathInt pathSdMayT, by decide⟩
def zigSdMayT : Zigzag Int := ⟨baseSdMayT, by decide⟩
def rowSdMayT : CutChain baseSdMayT.items.length := ⟨[0, 3, 6, 10], by decide, by decide, by decide⟩
def rowSdMayT_1 : CutChain baseSdMayT.items.length := ⟨[0, 10], by decide, by decide, by decide⟩
def rSLSearch0 : BlockRule.{0} := sameLevelSearchLeadRule 0 noCapRule
def tSLSearch0 : LevelTower rSLSearch0 .firstSegment baseSdMayT := ⟨⟨[rowSdMayT], by decide⟩, by decide, by decide⟩
def dSLSearch0 := (mkOscDecomp rSLSearch0 baseSdMayT tSLSearch0 (by decide) (by decide)).get (by decide)

def rCN_sd_may_t : BlockRule.{0} := carryNineRule ⟨.seeded, .afterNine, .mayIncludeFirst, true⟩
def tCN_sd_may_t : LevelTower rCN_sd_may_t .firstSegment baseSdMayT :=
  ⟨⟨[rowSdMayT, rowSdMayT_1], by decide⟩, by decide, by decide⟩
def dCN_sd_may_t :=
  (mkOscDecompCompleted rCN_sd_may_t baseSdMayT tCN_sd_may_t (by decide) (by decide) (by decide) (by decide)).get (by decide)

def pathSdMayF : List Int := [10, 20, 14, 26, 24, 25, 10, 20, 12, 18, 14, 30, 22, 32, 27]
def baseSdMayF : AltSeq Int := ⟨segsOfPathInt pathSdMayF, by decide⟩
def zigSdMayF : Zigzag Int := ⟨baseSdMayF, by decide⟩
def rowSdMayF : CutChain baseSdMayF.items.length := ⟨[0, 3, 6, 14], by decide, by decide, by decide⟩
def rowSdMayF_1 : CutChain baseSdMayF.items.length := ⟨[0, 14], by decide, by decide, by decide⟩
def rCN_sd_may_f : BlockRule.{0} := carryNineRule ⟨.seeded, .afterNine, .mayIncludeFirst, false⟩
def tCN_sd_may_f : LevelTower rCN_sd_may_f .firstSegment baseSdMayF :=
  ⟨⟨[rowSdMayF, rowSdMayF_1], by decide⟩, by decide, by decide⟩
def dCN_sd_may_f :=
  (mkOscDecompCompleted rCN_sd_may_f baseSdMayF tCN_sd_may_f (by decide) (by decide) (by decide) (by decide)).get (by decide)

/-- 来源研究稿 `Research2555/Reachability.lean`（`sameLevelSearchLead0_osc_10segs`）。
在 `sameLevelSearchLeadRule 0 noCapRule` 的 10 段规范塔上，第 2 粗段起笔 `.up`、收笔与净价 `.down`，
买侧 `cut = 3` 处起笔为 `false`，收笔与净价为 `true`。
所用 10 段折线与规范塔与 `ChanTest.Closeout2320Witnesses.oscillationBuy_flip_reachable` 重叠，
本条以 #2555 参数化读取器接口陈述并显式给出长度 10。 -/
theorem sameLevelSearchLead0_osc_10segs :
    baseSdMayT.items.length = 10 ∧
    ValidDecomp tSLSearch0 = true ∧ IsCanonical tSLSearch0 = true ∧
    readOpen dSLSearch0 2 = some .up ∧ readClose dSLSearch0 2 = some .down ∧
    readPrice dSLSearch0 2 = some .down ∧
    oscillationPoint_open dSLSearch0 .up 3 = false ∧
    oscillationPoint_close dSLSearch0 .up 3 = true ∧
    oscillationPoint_price dSLSearch0 .up 3 = true := by decide

/-- 来源研究稿 `Research2555/Reachability.lean`（`carryNine_all8_and_cleanSplit_osc_reachable`）。
`carryNineRule` 全部八组参数与 `cleanSplitRule` 在规范塔的深度 1 分解上的震荡买卖点翻转见证。 -/
theorem carryNine_all8_and_cleanSplit_osc_reachable :
    (ValidDecomp tCN_cb_may_t = true ∧ IsCanonical tCN_cb_may_t = true ∧
      oscillationPoint_open dCN_cb_may_t .up 3 = false ∧ oscillationPoint_close dCN_cb_may_t .up 3 = true ∧
      oscillationPoint_price dCN_cb_may_t .up 3 = true) ∧
    (ValidDecomp tCN_cb_may_f = true ∧ IsCanonical tCN_cb_may_f = true ∧
      oscillationPoint_open dCN_cb_may_f .up 3 = false ∧ oscillationPoint_close dCN_cb_may_f .up 3 = true ∧
      oscillationPoint_price dCN_cb_may_f .up 3 = true) ∧
    (ValidDecomp tCN_cb_req_t = true ∧ IsCanonical tCN_cb_req_t = true ∧
      oscillationPoint_open dCN_cb_req_t .up 3 = false ∧ oscillationPoint_close dCN_cb_req_t .up 3 = true ∧
      oscillationPoint_price dCN_cb_req_t .up 3 = true) ∧
    (ValidDecomp tCN_cb_req_f = true ∧ IsCanonical tCN_cb_req_f = true ∧
      oscillationPoint_open dCN_cb_req_f .up 3 = false ∧ oscillationPoint_close dCN_cb_req_f .up 3 = true ∧
      oscillationPoint_price dCN_cb_req_f .up 3 = true) ∧
    (ValidDecomp tCN_sd_req_t = true ∧ IsCanonical tCN_sd_req_t = true ∧
      oscillationPoint_open dCN_sd_req_t .up 3 = false ∧ oscillationPoint_close dCN_sd_req_t .up 3 = true ∧
      oscillationPoint_price dCN_sd_req_t .up 3 = true) ∧
    (ValidDecomp tCN_sd_req_f = true ∧ IsCanonical tCN_sd_req_f = true ∧
      oscillationPoint_open dCN_sd_req_f .up 3 = false ∧ oscillationPoint_close dCN_sd_req_f .up 3 = true ∧
      oscillationPoint_price dCN_sd_req_f .up 3 = true) ∧
    (ValidDecomp tCN_sd_may_t = true ∧ IsCanonical tCN_sd_may_t = true ∧
      oscillationPoint_open dCN_sd_may_t .up 3 = false ∧ oscillationPoint_close dCN_sd_may_t .up 3 = true ∧
      oscillationPoint_price dCN_sd_may_t .up 3 = true) ∧
    (ValidDecomp tCN_sd_may_f = true ∧ IsCanonical tCN_sd_may_f = true ∧
      oscillationPoint_open dCN_sd_may_f .down 3 = true ∧ oscillationPoint_close dCN_sd_may_f .down 3 = false ∧
      oscillationPoint_price dCN_sd_may_f .down 3 = true) ∧
    (ValidDecomp tClean_osc = true ∧ IsCanonical tClean_osc = true ∧
      oscillationPoint_open dClean_osc .up 3 = false ∧ oscillationPoint_close dClean_osc .up 3 = true ∧
      oscillationPoint_price dClean_osc .up 3 = true) := by decide

/-! ### 4. `sameLevelSearchLeadRule 1` 具体子规则（11 段折线，来源独审 `Delegate.lean`） -/

def rSLSearch1Delegate : BlockRule.{0} := sameLevelSearchLeadRule 1 rCN_cb_may_t
def rowSLSearch1Delegate1 : CutChain baseCB.items.length := ⟨[0, 10], by decide, by decide, by decide⟩
def tSLSearch1Delegate : LevelTower rSLSearch1Delegate .firstSegment baseCB :=
  ⟨⟨[rowCB, rowSLSearch1Delegate1], by decide⟩, by decide, by decide⟩
def dSLSearch1Delegate :=
  (mkOscDecompCompleted rSLSearch1Delegate baseCB tSLSearch1Delegate (by decide) (by decide) (by decide) (by decide)).get (by decide)

/-- 来源独审补证 `Delegate.lean`（`Audit2555.Delegate.concrete`）。
基于 11 段折线 `baseCB` 构造的 `sameLevelSearchLeadRule 1 (carryNineRule CarryNineParams.default)` 塔上，
本定理核验合法与规范性，以及买侧 `cut = 3` 处起笔为 `false`，收笔与净价为 `true`（具体子规则可达见证）。 -/
theorem sameLevelSearchLead1_delegate_osc_11segs :
    ValidDecomp tSLSearch1Delegate = true ∧ IsCanonical tSLSearch1Delegate = true ∧
    oscillationPoint_open dSLSearch1Delegate .up 3 = false ∧
    oscillationPoint_close dSLSearch1Delegate .up 3 = true ∧
    oscillationPoint_price dSLSearch1Delegate .up 3 = true := by decide +kernel

end ChanTest.Fm2555OscReachabilityWitnesses
