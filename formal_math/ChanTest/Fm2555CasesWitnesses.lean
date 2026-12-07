module

public import Chan.Defs.Level.SameLevel
public import Chan.Defs.Level.CarryNine
public import Chan.Defs.Level.Canonical
public import Chan.Defs.Alt.Zigzag
public import ChanTest.Fm2555StructureWitnesses

/-!
# 研究稿三个数字化回归算例（#2555，Refs #2570）

本模块收纳票 #2555 研究稿 `Cases.lean` 中的三个数字化算例，**仅作回归入库，不作读法选型依据**。
依 #2555 结论与独审订正表：三个算例中的价格、切点与侧别均为研究者的构造选择，
**不是缠论博文原文实例的复算**：

1. `ChanTest.Fm2555CasesWitnesses.case054_d0_all_agree`：
   以第 54 课 `d1 = g2` 情形为蓝本构造的深度 0 输入（截到 `g3`，未覆盖 `d2 = g4`），
   中枢核为 `[160, 160]`；在 `cut = 4` 处卖侧七种触边候选全真，买侧前三候选全假
   （买侧七种全假由 `ChanTest.Fm2555MatrixAndExtraWitnesses.extra_negativeCases` 补齐）。
   原文仅称该段属震荡，未在该切点明定震荡卖点。
2. `ChanTest.Fm2555CasesWitnesses.case054_d1_all_agree`：
   四组 3 段奇数块构造的深度 1 规范塔示意，本定理核验合法与规范性、中枢核为 `[150, 165]`，
   在 `cut = 4` 买侧七种触边候选全真、卖侧前三候选全假（卖侧七种全假见
   `ChanTest.Fm2555MatrixAndExtraWitnesses.extra_negativeCases`）。
   第 54 课原文 `d7g7` 向上且三卖与否随分解而变，本例不对应 `d7g7` 的数字化复算。
3. `ChanTest.Fm2555CasesWitnesses.case033_d1_all_agree`：
   基于 28 段构造输入 `path033_d1` 与默认 `carryNineRule` 的深度 1 算例（九个 3 段奇数块、恒真力度判定、下跌买侧），
   C1 至 C8 在 `cut = 9` 买侧全真、卖侧前三候选全假（卖侧八种全假与非规范性由
   `ChanTest.Fm2555MatrixAndExtraWitnesses.extra_negativeCases` 核验）。
   **特别说明**：本例所用的塔 `ChanTest.Fm2555CasesWitnesses.tower033_cn` 满足 `ValidDecomp = true`，
   但**不是规范塔**（`IsCanonical = false`）。
-/

@[expose] public section

namespace ChanTest.Fm2555CasesWitnesses

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.DirectionReadersDefs ChanTest.Fm2555StructureWitnesses

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def ruleSL0Cases : BlockRule.{0} := sameLevelRule 0 (carryNineRule CarryNineParams.default)

/-! ### 回归算例 1（深度 0 单点核构造输入） -/

def path054_d0 : List Int := [185, 160, 170, 150, 160, 140, 155]
def base054_d0 : AltSeq Int := ⟨segsOfPathInt path054_d0, by decide⟩
def zig054_d0 : Zigzag Int := ⟨base054_d0, by decide⟩

def z054_d0 : Center Int := (Center.window? base054_d0.items 1 4).get (by decide)

def led054_d0 : StageLedger ruleSL0Cases 0 base054_d0.items [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg base054_d0.items[i.val]
  legal := by decide
  completed := []
  aligned := by decide
  centers := [z054_d0]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 0
  originBounded := by decide

def decomp054_d0 : Decomposition Int :=
  ⟨0, ruleSL0Cases, base054_d0.items, [0], led054_d0,
    fun i => base054_d0.items[i]?.map Seg.dir, by intro _ _; rfl⟩

/-- 来源研究稿 `Research2555/Cases.lean`（`case054_d0_all_agree`），仅作回归。
构造的深度 0 单点核输入（非原文实例复算）：中枢核 `[160, 160]`，
`cut = 4` 处卖侧 C1 至 C7 全为 `true`，买侧 C1 至 C3 为 `false`
（买侧七项全假见 `ChanTest.Fm2555MatrixAndExtraWitnesses.extra_negativeCases`）。 -/
theorem case054_d0_all_agree :
    z054_d0.core = ⟨160, 160, by decide⟩ ∧
    oscillationPoint_open decomp054_d0 .down 4 = true ∧
    oscillationPoint_close decomp054_d0 .down 4 = true ∧
    oscillationPoint_price decomp054_d0 .down 4 = true ∧
    oscillationPoint_openClose decomp054_d0 .down 4 = true ∧
    oscillationPoint_openPrice decomp054_d0 .down 4 = true ∧
    oscillationPoint_closePrice decomp054_d0 .down 4 = true ∧
    oscillationPoint_allThree decomp054_d0 .down 4 = true ∧
    oscillationPoint_open decomp054_d0 .up 4 = false ∧
    oscillationPoint_close decomp054_d0 .up 4 = false ∧
    oscillationPoint_price decomp054_d0 .up 4 = false := by decide

/-! ### 回归算例 2（深度 1 四组 3 段奇数块示意） -/

def path054_d1 : List Int := [150, 165, 155, 170, 145, 160, 140, 162, 148, 165, 145, 155, 148]
def base054_d1 : AltSeq Int := ⟨segsOfPathInt path054_d1, by decide⟩
def zig054_d1 : Zigzag Int := ⟨base054_d1, by decide⟩
def row054_d1 : CutChain base054_d1.items.length := ⟨[0, 3, 6, 9, 12], by decide, by decide, by decide⟩
def tower054_d1 : LevelTower ruleSL0Cases .firstSegment base054_d1 := ⟨⟨[row054_d1], by decide⟩, by decide, by decide⟩

def xs054_d1 := ((tower054_d1.stages?).get (by decide)).2.items
def z054_d1 : Center Int := (Center.window? xs054_d1 0 4).get (by decide)

def led054_d1 : StageLedger ruleSL0Cases 1 xs054_d1 [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg xs054_d1[i.val]
  legal := by decide
  completed := []
  aligned := by decide
  centers := [z054_d1]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 0
  originBounded := by decide

def cert054_d1 (ys : List (Seg Int)) (ms : List Nat) : Option (StageLedger ruleSL0Cases 1 ys ms) :=
  if h : ys = xs054_d1 then if hm : ms = [0] then some (h ▸ hm ▸ led054_d1) else none else none

def decomp054_d1 : Decomposition Int :=
  (Decomposition.ofTowerStage? tower054_d1 1 cert054_d1).get (by decide)

/-- 来源研究稿 `Research2555/Cases.lean`（`case054_d1_all_agree`），仅作回归。
构造的四组 3 段奇数块深度 1 规范塔示意（非第 54 课 `d7g7` 原文实例复算）：中枢核 `[150, 165]`，
`cut = 4` 处买侧 C1 至 C7 全为 `true`，卖侧 C1 至 C3 为 `false`
（卖侧七项全假见 `ChanTest.Fm2555MatrixAndExtraWitnesses.extra_negativeCases`）。 -/
theorem case054_d1_all_agree :
    ValidDecomp tower054_d1 = true ∧ IsCanonical tower054_d1 = true ∧
    z054_d1.core = ⟨150, 165, by decide⟩ ∧
    oscillationPoint_open decomp054_d1 .up 4 = true ∧
    oscillationPoint_close decomp054_d1 .up 4 = true ∧
    oscillationPoint_price decomp054_d1 .up 4 = true ∧
    oscillationPoint_openClose decomp054_d1 .up 4 = true ∧
    oscillationPoint_openPrice decomp054_d1 .up 4 = true ∧
    oscillationPoint_closePrice decomp054_d1 .up 4 = true ∧
    oscillationPoint_allThree decomp054_d1 .up 4 = true ∧
    oscillationPoint_open decomp054_d1 .down 4 = false ∧
    oscillationPoint_close decomp054_d1 .down 4 = false ∧
    oscillationPoint_price decomp054_d1 .down 4 = false := by decide

/-! ### 回归算例 3（深度 1 九个 3 段奇数块构造算例，塔合法但非规范） -/

def path033_d1 : List Int :=
  [ 70, 55, 68, 50,
    54, 49, 65,
    56, 60, 50,
    55, 45, 58,
    56, 57, 25,
    35, 20, 38,
    36, 37, 15,
    30, 20, 35,
    32, 33, 10,
    15 ]

def base033_d1 : AltSeq Int := ⟨segsOfPathInt path033_d1, by decide⟩
def zig033_d1 : Zigzag Int := ⟨base033_d1, by decide⟩
def ruleCNDefCases : BlockRule.{0} := carryNineRule CarryNineParams.default
def row033_d1 : CutChain base033_d1.items.length :=
  ⟨[0, 3, 6, 9, 12, 15, 18, 21, 24, 27], by decide, by decide, by decide⟩
def row033_d2 : CutChain base033_d1.items.length := ⟨[0, 27], by decide, by decide, by decide⟩
def tower033_cn : LevelTower ruleCNDefCases .firstSegment base033_d1 :=
  ⟨⟨[row033_d1, row033_d2], by decide⟩, by decide, by decide⟩

def xs033_cn := (((tower033_cn.stages?).get (by decide)).1[1]'(by decide)).1.items
def zA033_cn : Center Int := (Center.window? xs033_cn 0 3).get (by decide)
def zB033_cn : Center Int := (Center.window? xs033_cn 5 8).get (by decide)
def fin033_cn : Finished xs033_cn := ⟨0, 9, by decide, [zA033_cn, zB033_cn], by decide, by decide, by decide⟩

def led033_cn : StageLedger ruleCNDefCases 1 xs033_cn [0, 9] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg xs033_cn[i.val]
  legal := by decide
  completed := [fin033_cn]
  aligned := by decide
  centers := [zA033_cn, zB033_cn]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 9
  originBounded := by decide

def cert033_cn (ys : List (Seg Int)) (ms : List Nat) : Option (StageLedger ruleCNDefCases 1 ys ms) :=
  if h : ys = xs033_cn then if hm : ms = [0, 9] then some (h ▸ hm ▸ led033_cn) else none else none

def decomp033_cn : Decomposition Int :=
  (Decomposition.ofTowerStage? tower033_cn 1 cert033_cn).get (by decide)

/-- 来源研究稿 `Research2555/Cases.lean`（`case033_d1_all_agree`），仅作回归。
基于 28 段构造输入 `path033_d1` 的深度 1 下跌侧恒真力度算例（非第 33 课原文实例复算）：所用塔 `tower033_cn` 合法
（`ValidDecomp = true`）但不是规范塔（`IsCanonical = false`，见
`ChanTest.Fm2555MatrixAndExtraWitnesses.extra_negativeCases`）；
`cut = 9` 买侧 C1 至 C8 全为 `true`，卖侧 C1 至 C3 为 `false`
（卖侧八项全假亦见 `ChanTest.Fm2555MatrixAndExtraWitnesses.extra_negativeCases`）。 -/
theorem case033_d1_all_agree :
    ValidDecomp tower033_cn = true ∧
    firstPoint_open decomp033_cn trueJudge .up 9 = true ∧
    firstPoint_close decomp033_cn trueJudge .up 9 = true ∧
    firstPoint_price decomp033_cn trueJudge .up 9 = true ∧
    firstPoint_openClose decomp033_cn trueJudge .up 9 = true ∧
    firstPoint_openPrice decomp033_cn trueJudge .up 9 = true ∧
    firstPoint_closePrice decomp033_cn trueJudge .up 9 = true ∧
    firstPoint_allThree decomp033_cn trueJudge .up 9 = true ∧
    firstPoint_noConnDir decomp033_cn trueJudge .up 9 = true ∧
    firstPoint_open decomp033_cn trueJudge .down 9 = false ∧
    firstPoint_close decomp033_cn trueJudge .down 9 = false ∧
    firstPoint_price decomp033_cn trueJudge .down 9 = false := by decide

end ChanTest.Fm2555CasesWitnesses
