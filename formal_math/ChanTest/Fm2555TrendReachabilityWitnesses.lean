module

public import Chan.Defs.Level.CarryNine
public import Chan.Defs.Level.CleanSplit
public import Chan.Defs.Level.Canonical
public import Chan.Defs.Alt.Zigzag
public import ChanTest.Fm2555OscReachabilityWitnesses

/-!
# 一类买卖点逐规则可达性与 C8 和 C9 分离见证（规范塔的深度 1 分解，#2555，Refs #2570）

本模块收纳票 #2555 研究稿 `Reachability.lean` 与独审补证 `Seeded.lean`、`Joined.lean` 中，
`cleanSplitRule` 与 `carryNineRule` 全部八组参数在规范塔的深度 1 分解上的一类买卖点连接段读法翻转见证：

1. `ChanTest.Fm2555TrendReachabilityWitnesses.carryNine_default_and_cleanSplit_firstPoint_33segs`：
   33 段例中，第 1、2 组及 `cleanSplitRule` 均是起笔一买假、收笔和净价一买真（`cut = 9`，恒真力度）。
   本定理另列第 1 组及 `cleanSplitRule` 的 C8 真（以及第 1 组的 C4 假、C6 真）；
   `ChanTest.Fm2555BridgeFramesWitnesses.P33.verified_t` 的真实力度证书针对默认第 1 组。
2. `ChanTest.Fm2555TrendReachabilityWitnesses.carryNine_requireEntry_all4_firstPoint_41segs`：
   41 段共端折线规范塔，覆盖 `carryNineRule` 第 3 至 6 组（`requireEntry` 四组），
   在恒真力度判定与 `cut = 10` 买侧上起笔为假，收笔与净价为真（与主干 86 段见证
   `ChanTest.Closeout2320Witnesses.trendFirstBuy_flip_reachable` 覆盖组 5 有交集，此处覆盖全部四组且长度为 41）。
3. `ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_t_firstPoint_37segs` 与
   `ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_f_firstPoint_37segs`（来源独审 `Seeded.lean`）：
   37 段一般交替基底规范塔（含退化与跳空，不作连续行情），覆盖 `carryNineRule` 第 7、8 组，
   在恒真力度判定与 `cut = 9` 买侧上 C1 与 C8 为真、C2 与 C9 为假，同时给出规范塔上 C8 为真而 C9 为假的分离见证。
4. `ChanTest.Fm2555TrendReachabilityWitnesses.seeded_joined_79segs_history`、
   `ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_t_joined_79segs` 与
   `ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_f_joined_79segs`（来源独审 `Joined.lean`）：
   79 段非退化共端折线规范塔，覆盖 `carryNineRule` 第 7、8 组（不宣称最短；
   接同一历史 `Chan.Defs.Dynamics.DivFrame` 与主干真实 `Chan.Defs.Dynamics.divJudge` 的版本见 `ChanTest.Fm2555JoinedFrameWitnesses`）。

连接段读法（C1 至 C9）原文未定，并列登记；上述见证只报告在指定规则与力度判定下的真值差异。
-/

@[expose] public section

namespace ChanTest.Fm2555TrendReachabilityWitnesses

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.DirectionReadersDefs ChanTest.Fm2555StructureWitnesses ChanTest.Fm2555OscReachabilityWitnesses

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-! ### 1. 33 段规范塔：`carryNineRule` 第 1、2 组与 `cleanSplitRule` -/

def pathFP33 : List Int :=
  [ 500, 560, 510, 550, 448,
    480, 456, 490,
    484, 488, 448,
    460, 450, 456, 320,
    344, 328, 336, 200,
    240, 208, 232, 188,
    194, 120, 198,
    195, 196, 128,
    160, 132, 340, 80,
    100 ]

def baseFP33 : AltSeq Int := ⟨segsOfPathInt pathFP33, by decide⟩
def zigFP33 : Zigzag Int := ⟨baseFP33, by decide⟩
def rowFP33_0 : CutChain baseFP33.items.length :=
  ⟨[0, 4, 7, 10, 14, 18, 22, 25, 28, 32], by decide, by decide, by decide⟩
def rowFP33_1 : CutChain baseFP33.items.length := ⟨[0, 32], by decide, by decide, by decide⟩

def tFP33_def : LevelTower rCN_cb_may_t .firstSegment baseFP33 :=
  ⟨⟨[rowFP33_0, rowFP33_1], by decide⟩, by decide, by decide⟩
def tFP33_nolead : LevelTower rCN_cb_may_f .firstSegment baseFP33 :=
  ⟨⟨[rowFP33_0, rowFP33_1], by decide⟩, by decide, by decide⟩
def tFP33_clean : LevelTower rClean0 .firstSegment baseFP33 :=
  ⟨⟨[rowFP33_0, rowFP33_1], by decide⟩, by decide, by decide⟩

/-- 测试夹具：由深度 1 含完成块 `[0, 9)` 与两枢 `[0, 3)`、`[5, 8)` 的塔构造整数价一类点分解；
仅构造分解，本身不保证 `ValidDecomp` 或 `IsCanonical`（具体输入在对应见证定理中另行核验）。 -/
def mkFPDecomp9 (base : AltSeq Int) (r : BlockRule.{0}) (t : LevelTower r .firstSegment base)
    (hs : t.stages?.isSome = true)
    (hl : 1 < ((t.stages?).get hs).1.length)
    (hleg : (r.rank 1 (((t.stages?).get hs).1[1]'hl).1.items [] 0 9).isSome = true) :
    Option (Decomposition Int) :=
  let xs := (((t.stages?).get hs).1[1]'hl).1.items
  if ha : (Center.window? xs 0 3).isSome ∧ (Center.window? xs 5 8).isSome then
    let cA := (Center.window? xs 0 3).get ha.1
    let cB := (Center.window? xs 5 8).get ha.2
    if hfin : (0 < 9 ∧ 9 ≤ xs.length) ∧
        (∀ z ∈ [cA, cB], 0 ≤ z.start ∧ z.stop ≤ 9 ∧ xs.extract z.start z.stop = z.cover) ∧
        ([cA, cB] : List (Center Int)).Pairwise (fun a b => a.stop ≤ b.start) ∧
        (∀ i ∈ List.range 9, 0 ≤ i → i + 3 ≤ 9 → CanSeedCenter xs i = true →
          ([cA, cB] : List (Center Int)).any (fun z => decide (i < z.stop ∧ z.start < i + 3)) = true) then
      let f : Finished xs := ⟨0, 9, hfin.1, [cA, cB], hfin.2.1, hfin.2.2.1, hfin.2.2.2⟩
      let led : StageLedger r 1 xs [0, 9] := {
        validMarks := ⟨by simp, by decide, by intro j hj; simp at hj; rcases hj with rfl | rfl <;> omega⟩
        price := fun i => DirectedEndpoints.fromSeg xs[i.val]
        legal := by
          intro p hp
          have heq : p = ((0, 9), 0) := by simpa using hp
          subst heq; simpa using hleg
        completed := [f]
        aligned := by simp [f]
        centers := [cA, cB]
        chronological := hfin.2.2.1
        actual := by
          intro z hz
          have h := hfin.2.1 z hz
          exact ⟨le_trans h.2.1 hfin.1.2, h.2.2⟩
        respectsCuts := by
          intro z hz j hj
          have h := hfin.2.1 z hz
          simp at hj
          rcases hj with rfl | rfl
          · exact Or.inl h.1
          · exact Or.inr h.2.1
        accounts := by
          intro b hb
          simp at hb; subst hb
          have h1 := hfin.2.1 cA (by simp)
          have h2 := hfin.2.1 cB (by simp)
          simp [f, h1.2.1, h2.2.1]
        origin := 9
        originBounded := hfin.1.2
      }
      Decomposition.ofTowerStage? t 1 fun ys ms =>
        if h1 : ys = xs then if h2 : ms = [0, 9] then some (h1 ▸ h2 ▸ led) else none else none
    else none
  else none

def dFP33_def := (mkFPDecomp9 baseFP33 rCN_cb_may_t tFP33_def (by decide) (by decide) (by decide)).get (by decide)
def dFP33_nolead := (mkFPDecomp9 baseFP33 rCN_cb_may_f tFP33_nolead (by decide) (by decide) (by decide)).get (by decide)
def dFP33_clean := (mkFPDecomp9 baseFP33 rClean0 tFP33_clean (by decide) (by decide) (by decide)).get (by decide)

/-- 来源研究稿 `Research2555/Reachability.lean`（`carryNine_default_and_cleanSplit_firstPoint_33segs`）。
33 段共端折线规范塔，在 `carryNineRule` 第 1、2 组与 `cleanSplitRule` 上以恒真力度判定于 `cut = 9` 买侧翻转连接段读法；
本定理另列第 1 组及 `cleanSplitRule` 的 C8 真（以及第 1 组的 C4 假、C6 真）。 -/
theorem carryNine_default_and_cleanSplit_firstPoint_33segs :
    baseFP33.items.length = 33 ∧
    (ValidDecomp tFP33_def = true ∧ IsCanonical tFP33_def = true ∧
      firstPoint_open dFP33_def trueJudge .up 9 = false ∧
      firstPoint_close dFP33_def trueJudge .up 9 = true ∧
      firstPoint_price dFP33_def trueJudge .up 9 = true ∧
      firstPoint_openClose dFP33_def trueJudge .up 9 = false ∧
      firstPoint_closePrice dFP33_def trueJudge .up 9 = true ∧
      firstPoint_noConnDir dFP33_def trueJudge .up 9 = true) ∧
    (ValidDecomp tFP33_nolead = true ∧ IsCanonical tFP33_nolead = true ∧
      firstPoint_open dFP33_nolead trueJudge .up 9 = false ∧
      firstPoint_close dFP33_nolead trueJudge .up 9 = true ∧
      firstPoint_price dFP33_nolead trueJudge .up 9 = true) ∧
    (ValidDecomp tFP33_clean = true ∧ IsCanonical tFP33_clean = true ∧
      firstPoint_open dFP33_clean trueJudge .up 9 = false ∧
      firstPoint_close dFP33_clean trueJudge .up 9 = true ∧
      firstPoint_price dFP33_clean trueJudge .up 9 = true ∧
      firstPoint_noConnDir dFP33_clean trueJudge .up 9 = true) := by decide +kernel

/-! ### 2. 41 段规范塔：`carryNineRule` 四组 `requireEntry` 参数 -/

def pathFPReq41 : List Int :=
  [ 600, 660, 640, 650, 500,
    560, 540, 550, 450,
    490, 480, 485, 448,
    470, 465, 468, 448,
    460, 452, 456, 320,
    344, 336, 340, 200,
    240, 225, 230, 188,
    198, 194, 196, 120,
    192, 190, 191, 128,
    185, 180, 340, 80,
    100 ]

def baseFPReq41 : AltSeq Int := ⟨segsOfPathInt pathFPReq41, by decide⟩
def zigFPReq41 : Zigzag Int := ⟨baseFPReq41, by decide⟩
def rowFPReq41_0 : CutChain baseFPReq41.items.length :=
  ⟨[0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40], by decide, by decide, by decide⟩
def rowFPReq41_1 : CutChain baseFPReq41.items.length := ⟨[0, 40], by decide, by decide, by decide⟩

def tFP41_cb_req_t : LevelTower rCN_cb_req_t .firstSegment baseFPReq41 :=
  ⟨⟨[rowFPReq41_0, rowFPReq41_1], by decide⟩, by decide, by decide⟩
def tFP41_cb_req_f : LevelTower rCN_cb_req_f .firstSegment baseFPReq41 :=
  ⟨⟨[rowFPReq41_0, rowFPReq41_1], by decide⟩, by decide, by decide⟩
def tFP41_sd_req_t : LevelTower rCN_sd_req_t .firstSegment baseFPReq41 :=
  ⟨⟨[rowFPReq41_0, rowFPReq41_1], by decide⟩, by decide, by decide⟩
def tFP41_sd_req_f : LevelTower rCN_sd_req_f .firstSegment baseFPReq41 :=
  ⟨⟨[rowFPReq41_0, rowFPReq41_1], by decide⟩, by decide, by decide⟩

/-- 测试夹具：由深度 1 含完成块 `[0, 10)` 与两枢 `[1, 4)`、`[6, 9)` 的塔构造 41 段 `requireEntry` 分解；
仅构造分解，本身不保证 `ValidDecomp` 或 `IsCanonical`（具体输入在对应见证定理中另行核验）。 -/
def mkFPDecompReq (r : BlockRule.{0}) (t : LevelTower r .firstSegment baseFPReq41)
    (hs : t.stages?.isSome = true)
    (hl : 1 < ((t.stages?).get hs).1.length)
    (hleg : (r.rank 1 (((t.stages?).get hs).1[1]'hl).1.items [] 0 10).isSome = true) :
    Option (Decomposition Int) :=
  let xs := (((t.stages?).get hs).1[1]'hl).1.items
  if ha : (Center.window? xs 1 4).isSome ∧ (Center.window? xs 6 9).isSome then
    let cA := (Center.window? xs 1 4).get ha.1
    let cB := (Center.window? xs 6 9).get ha.2
    if hfin : (0 < 10 ∧ 10 ≤ xs.length) ∧
        (∀ z ∈ [cA, cB], 0 ≤ z.start ∧ z.stop ≤ 10 ∧ xs.extract z.start z.stop = z.cover) ∧
        ([cA, cB] : List (Center Int)).Pairwise (fun a b => a.stop ≤ b.start) ∧
        (∀ i ∈ List.range 10, 0 ≤ i → i + 3 ≤ 10 → CanSeedCenter xs i = true →
          ([cA, cB] : List (Center Int)).any (fun z => decide (i < z.stop ∧ z.start < i + 3)) = true) then
      let f : Finished xs := ⟨0, 10, hfin.1, [cA, cB], hfin.2.1, hfin.2.2.1, hfin.2.2.2⟩
      let led : StageLedger r 1 xs [0, 10] := {
        validMarks := ⟨by simp, by decide, by intro j hj; simp at hj; rcases hj with rfl | rfl <;> omega⟩
        price := fun i => DirectedEndpoints.fromSeg xs[i.val]
        legal := by
          intro p hp
          have heq : p = ((0, 10), 0) := by simpa using hp
          subst heq; simpa using hleg
        completed := [f]
        aligned := by simp [f]
        centers := [cA, cB]
        chronological := hfin.2.2.1
        actual := by
          intro z hz
          have h := hfin.2.1 z hz
          exact ⟨le_trans h.2.1 hfin.1.2, h.2.2⟩
        respectsCuts := by
          intro z hz j hj
          have h := hfin.2.1 z hz
          simp at hj
          rcases hj with rfl | rfl
          · exact Or.inl h.1
          · exact Or.inr h.2.1
        accounts := by
          intro b hb
          simp at hb; subst hb
          have h1 := hfin.2.1 cA (by simp)
          have h2 := hfin.2.1 cB (by simp)
          simp [f, h1.2.1, h2.2.1]
        origin := 10
        originBounded := hfin.1.2
      }
      Decomposition.ofTowerStage? t 1 fun ys ms =>
        if h1 : ys = xs then if h2 : ms = [0, 10] then some (h1 ▸ h2 ▸ led) else none else none
    else none
  else none

def dFP41_cb_req_t := (mkFPDecompReq rCN_cb_req_t tFP41_cb_req_t (by decide) (by decide) (by decide)).get (by decide)
def dFP41_cb_req_f := (mkFPDecompReq rCN_cb_req_f tFP41_cb_req_f (by decide) (by decide) (by decide)).get (by decide)
def dFP41_sd_req_t := (mkFPDecompReq rCN_sd_req_t tFP41_sd_req_t (by decide) (by decide) (by decide)).get (by decide)
def dFP41_sd_req_f := (mkFPDecompReq rCN_sd_req_f tFP41_sd_req_f (by decide) (by decide) (by decide)).get (by decide)

/-- 来源研究稿 `Research2555/Reachability.lean`（`carryNine_requireEntry_all4_firstPoint_41segs`）。
41 段共端折线规范塔，在 `carryNineRule` 四组 `requireEntry` 参数上以恒真力度判定于 `cut = 10` 买侧翻转连接段读法。 -/
theorem carryNine_requireEntry_all4_firstPoint_41segs :
    baseFPReq41.items.length = 41 ∧
    (ValidDecomp tFP41_cb_req_t = true ∧ IsCanonical tFP41_cb_req_t = true ∧
      firstPoint_open dFP41_cb_req_t trueJudge .up 10 = false ∧
      firstPoint_close dFP41_cb_req_t trueJudge .up 10 = true ∧
      firstPoint_price dFP41_cb_req_t trueJudge .up 10 = true) ∧
    (ValidDecomp tFP41_cb_req_f = true ∧ IsCanonical tFP41_cb_req_f = true ∧
      firstPoint_open dFP41_cb_req_f trueJudge .up 10 = false ∧
      firstPoint_close dFP41_cb_req_f trueJudge .up 10 = true ∧
      firstPoint_price dFP41_cb_req_f trueJudge .up 10 = true) ∧
    (ValidDecomp tFP41_sd_req_t = true ∧ IsCanonical tFP41_sd_req_t = true ∧
      firstPoint_open dFP41_sd_req_t trueJudge .up 10 = false ∧
      firstPoint_close dFP41_sd_req_t trueJudge .up 10 = true ∧
      firstPoint_price dFP41_sd_req_t trueJudge .up 10 = true) ∧
    (ValidDecomp tFP41_sd_req_f = true ∧ IsCanonical tFP41_sd_req_f = true ∧
      firstPoint_open dFP41_sd_req_f trueJudge .up 10 = false ∧
      firstPoint_close dFP41_sd_req_f trueJudge .up 10 = true ∧
      firstPoint_price dFP41_sd_req_f trueJudge .up 10 = true) := by decide +kernel

/-! ### 3. 37 段一般交替基底规范塔：`carryNineRule` 第 7、8 组与 C8 和 C9 分离（来源独审 `Seeded.lean`） -/

/-- 测试夹具（一般交替基底，含退化与跳空，不作连续行情）。 -/
def seeded37Vals : List (Int × Int) :=
  [(1100, 1100), (1100, 1540), (1100, 1100), (1254, 1254), (1078, 1430), (1254, 1254),
   (1100, 1100), (1100, 1430), (1100, 1100), (1276, 1276), (990, 1276), (1276, 1276),
   (1276, 946), (946, 1210), (1210, 1012), (1012, 1144), (1144, 616), (616, 880),
   (880, 550), (550, 1300), (638, 638), (440, 836), (638, 638), (836, 836),
   (330, 836), (836, 836), (770, 570), (570, 730), (730, 610), (610, 690),
   (690, 370), (370, 530), (530, 330), (330, 430), (220, 220), (220, 770), (220, 220)]

def seeded37BaseSeg (i : Nat) (a b : Int) : Seg Int :=
  ⟨if i % 2 == 0 then .down else .up,
   ⟨min a b, max a b, le_trans (min_le_left ..) (le_max_left ..)⟩,
   ⟨i, i, le_rfl⟩, a, b,
   ⟨min_le_left .., le_max_left ..⟩, ⟨min_le_right .., le_max_right ..⟩⟩

def seeded37Base : AltSeq Int := ⟨seeded37Vals.zipIdx.map (fun ((a, b), i) => seeded37BaseSeg i a b), by decide⟩
def seeded37Row0 : CutChain seeded37Base.items.length :=
  ⟨[0, 3, 6, 9, 12, 20, 23, 26, 34, 37], by decide, by decide, by decide⟩
def seeded37Row1 : CutChain seeded37Base.items.length := ⟨[0, 37], by decide, by decide, by decide⟩

def seeded37TowerT : LevelTower rCN_sd_may_t .firstSegment seeded37Base :=
  ⟨⟨[seeded37Row0, seeded37Row1], by decide⟩, by decide, by decide⟩
def seeded37DecT :=
  (mkFPDecomp9 seeded37Base rCN_sd_may_t seeded37TowerT (by decide) (by decide) (by decide)).get (by decide)

def seeded37TowerF : LevelTower rCN_sd_may_f .firstSegment seeded37Base :=
  ⟨⟨[seeded37Row0, seeded37Row1], by decide⟩, by decide, by decide⟩
def seeded37DecF :=
  (mkFPDecomp9 seeded37Base rCN_sd_may_f seeded37TowerF (by decide) (by decide) (by decide)).get (by decide)

/-- 来源独审补证 `Seeded.lean`（`Audit2555.Seeded.witness_t`）。
基于含退化与跳空的 37 段一般 `AltSeq` 夹具 `seeded37Base`（组 7：`seeded`、`mayIncludeFirst`、`searchLead = true`），
本定理核验合法与规范性，买侧 `cut = 9` 处 C1 与 C8 为 `true`、C2 与 C9 为 `false`，且整窗 `[3, 5)` 净方向为 `some .up`。 -/
theorem seeded_mayIncludeFirst_t_firstPoint_37segs :
    ValidDecomp seeded37TowerT = true ∧ IsCanonical seeded37TowerT = true ∧
    firstPoint_open seeded37DecT trueJudge .up 9 = true ∧
    firstPoint_close seeded37DecT trueJudge .up 9 = false ∧
    firstPoint_noConnDir seeded37DecT trueJudge .up 9 = true ∧
    c9 seeded37DecT trueJudge .up 9 = false ∧
    net seeded37DecT 3 5 = some .up := by decide +kernel

/-- 来源独审补证 `Seeded.lean`（`Audit2555.Seeded.witness_f`）。
同一 37 段一般 `AltSeq` 夹具在组 8（`seeded`、`mayIncludeFirst`、`searchLead = false`）上同样核验合法与规范性、
买侧 `cut = 9` 处 C1 与 C8 为 `true`、C2 与 C9 为 `false`，且整窗 `[3, 5)` 净方向为 `some .up`。 -/
theorem seeded_mayIncludeFirst_f_firstPoint_37segs :
    ValidDecomp seeded37TowerF = true ∧ IsCanonical seeded37TowerF = true ∧
    firstPoint_open seeded37DecF trueJudge .up 9 = true ∧
    firstPoint_close seeded37DecF trueJudge .up 9 = false ∧
    firstPoint_noConnDir seeded37DecF trueJudge .up 9 = true ∧
    c9 seeded37DecF trueJudge .up 9 = false ∧
    net seeded37DecF 3 5 = some .up := by decide +kernel

/-! ### 4. 79 段非退化共端折线规范塔：`carryNineRule` 第 7、8 组（来源独审 `Joined.lean`） -/

def joined79Prices : List Int :=
  [1348, 1100, 1540, 1100, 1540, 1100, 1540, 1100, 1540, 1206, 1430, 1078, 1430, 1078, 1430, 1078,
   1430, 1078, 1356, 1100, 1430, 1100, 1430, 1100, 1430, 1100, 1430, 1213, 1276, 990, 1276, 990,
   1276, 990, 1276, 990, 1253, 946, 1210, 1012, 1144, 616, 880, 550, 719, 440, 836, 440,
   836, 440, 836, 440, 836, 509, 836, 330, 836, 330, 836, 330, 836, 330, 645, 570,
   730, 610, 690, 370, 530, 330, 560, 220, 770, 220, 770, 220, 770, 220, 770, 220]

def joined79Seg (i : Nat) (a b : Int) : Seg Int :=
  { mkSegInt i a b with source := ⟨i, i + 1, by omega⟩ }

def joined79Base : AltSeq Int :=
  ⟨(joined79Prices.zip joined79Prices.tail).zipIdx.map (fun ((a, b), i) => joined79Seg i a b), by decide⟩

def joined79Zig : Zigzag Int := ⟨joined79Base, by decide⟩

/-- 来源独审补证 `Joined.lean`（`Audit2555.Joined.history`）。
核验 79 段折线相邻段共享端价与来源下标，且每段严格非退化、真实端价等于折线端点。 -/
theorem seeded_joined_79segs_history :
    joined79Base.items.length = 79 ∧
    (joined79Base.items.zip joined79Base.items.tail).all
      (fun p => decide (p.1.exit = p.2.entry ∧ p.1.source.last = p.2.source.first)) = true ∧
    joined79Base.items.all
      (fun s => decide (s.range.lo < s.range.hi ∧ s.entry = s.zigStart ∧ s.exit = s.zigEnd)) = true := by
  decide +kernel

def joined79Row0 : CutChain joined79Base.items.length :=
  ⟨[0, 9, 18, 27, 36, 44, 53, 62, 70, 79], by decide, by decide, by decide⟩
def joined79Row1 : CutChain joined79Base.items.length := ⟨[0, 79], by decide, by decide, by decide⟩

def joined79TowerT : LevelTower rCN_sd_may_t .firstSegment joined79Base :=
  ⟨⟨[joined79Row0, joined79Row1], by decide⟩, by decide, by decide⟩
def joined79DecT :=
  (mkFPDecomp9 joined79Base rCN_sd_may_t joined79TowerT (by decide) (by decide) (by decide)).get (by decide)

def joined79TowerF : LevelTower rCN_sd_may_f .firstSegment joined79Base :=
  ⟨⟨[joined79Row0, joined79Row1], by decide⟩, by decide, by decide⟩
def joined79DecF :=
  (mkFPDecomp9 joined79Base rCN_sd_may_f joined79TowerF (by decide) (by decide) (by decide)).get (by decide)

/-- 来源独审补证 `Joined.lean`（`Audit2555.Joined.witness_t`）。
79 段非退化共端折线规范塔在组 7（`seeded`、`mayIncludeFirst`、`searchLead = true`）下，
恒真力度判定买侧 `cut = 9` 处 C1 与 C8 为 `true`、C2 为 `false`。 -/
theorem seeded_mayIncludeFirst_t_joined_79segs :
    ValidDecomp joined79TowerT = true ∧ IsCanonical joined79TowerT = true ∧
    firstPoint_open joined79DecT trueJudge .up 9 = true ∧
    firstPoint_close joined79DecT trueJudge .up 9 = false ∧
    firstPoint_noConnDir joined79DecT trueJudge .up 9 = true := by decide +kernel

/-- 来源独审补证 `Joined.lean`（`Audit2555.Joined.witness_f`）。
79 段非退化共端折线规范塔在组 8（`seeded`、`mayIncludeFirst`、`searchLead = false`）下，
恒真力度判定买侧 `cut = 9` 处 C1 与 C8 为 `true`、C2 为 `false`。 -/
theorem seeded_mayIncludeFirst_f_joined_79segs :
    ValidDecomp joined79TowerF = true ∧ IsCanonical joined79TowerF = true ∧
    firstPoint_open joined79DecF trueJudge .up 9 = true ∧
    firstPoint_close joined79DecF trueJudge .up 9 = false ∧
    firstPoint_noConnDir joined79DecF trueJudge .up 9 = true := by decide +kernel

end ChanTest.Fm2555TrendReachabilityWitnesses
