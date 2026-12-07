import Chan.Defs.Level.SameLevel
import Chan.Defs.Level.CarryNine
import Chan.Defs.Level.Canonical
import Chan.Defs.Alt.Zigzag
import Research2555.Defs

namespace Research2555.Cases

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Research2555

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

/-- 由共端折线端点序列构造相邻交替的 `Seg Int` 列表。 -/
def mkSeg (i : Nat) (a b : Int) : Seg Int :=
  ⟨if a < b then .up else .down,
   ⟨min a b, max a b, le_trans (min_le_left ..) (le_max_left ..)⟩,
   ⟨i, i, le_rfl⟩,
   a, b,
   ⟨min_le_left .., le_max_left ..⟩,
   ⟨min_le_right .., le_max_right ..⟩⟩

def segsOfPath (path : List Int) : List (Seg Int) :=
  (path.zip path.tail).zipIdx.map fun ((a, b), i) => mkSeg i a b

def ruleSL0 : BlockRule.{0} := sameLevelRule 0 (carryNineRule CarryNineParams.default)

/-! ### 判例 1：第 54 课 `054:20`、`054:24`、`054:32-34`（深度 0，`d1 = g2` 震荡段 `d2g2`） -/

-- g0=185, d1=160, g1=170, d2=150, g2=160, d3=140, g3=155
-- 按 054:32 第二种分解 g0d1 + (d1g1 + g1d2 + d2g2) + g2d3，中枢核 [d1, g2] = [160, 160]。
-- 在切点 cut = 4（d2g2 结束处），d2g2 向上触及核上沿 160，检验震荡卖点（side = .down）。
def path054_d0 : List Int := [185, 160, 170, 150, 160, 140, 155]
def base054_d0 : AltSeq Int := ⟨segsOfPath path054_d0, by decide⟩
def zig054_d0 : Zigzag Int := ⟨base054_d0, by decide⟩

def z054_d0 : Center Int := (Center.window? base054_d0.items 1 4).get (by decide)

def led054_d0 : StageLedger ruleSL0 0 base054_d0.items [0] where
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
  ⟨0, ruleSL0, base054_d0.items, [0], led054_d0,
    fun i => base054_d0.items[i]?.map Seg.dir, by intro _ _; rfl⟩

/-- 判例 1（`054:32-34` 深度 0）：七种触边段候选读法在 `d2g2`（cut = 4）处结果完全一致（卖侧全真、买侧全假），无法区分候选。 -/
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

/-! ### 判例 2：第 54 课 `054:54-58`（深度 1，5 分钟中枢由 3 段 1 分钟块构成，后接 3 段 `d7g7` 震荡） -/

-- 4 个深度 1 粗块，每块含 3 条底层交替共端折线段（共 12 段），由 `sameLevelRule 0` 规范塔切出 [0,3,6,9,12]：
def path054_d1 : List Int := [150, 165, 155, 170, 145, 160, 140, 162, 148, 165, 145, 155, 148]
def base054_d1 : AltSeq Int := ⟨segsOfPath path054_d1, by decide⟩
def zig054_d1 : Zigzag Int := ⟨base054_d1, by decide⟩
def row054_d1 : CutChain base054_d1.items.length := ⟨[0, 3, 6, 9, 12], by decide, by decide, by decide⟩
def tower054_d1 : LevelTower ruleSL0 .firstSegment base054_d1 := ⟨⟨[row054_d1], by decide⟩, by decide, by decide⟩

def xs054_d1 := ((tower054_d1.stages?).get (by decide)).2.items
def z054_d1 : Center Int := (Center.window? xs054_d1 0 4).get (by decide)

def led054_d1 : StageLedger ruleSL0 1 xs054_d1 [0] where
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

def cert054_d1 (ys : List (Seg Int)) (ms : List Nat) : Option (StageLedger ruleSL0 1 ys ms) :=
  if h : ys = xs054_d1 then if hm : ms = [0] then some (h ▸ hm ▸ led054_d1) else none else none

def decomp054_d1 : Decomposition Int :=
  (Decomposition.ofTowerStage? tower054_d1 1 cert054_d1).get (by decide)

/-- 判例 2（`054:54-58` 深度 1 奇数三段块数字化）：规范塔合法，七种触边段候选读法在 cut = 4 处全部一致（买侧全真、卖侧全假）。 -/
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

/-! ### 判例 3：第 33 课 `033:24-26` 深度 1 标准下跌趋势 `A + b + B + c`（全部为奇数 3 段块） -/

-- 28 段底层交替共端折线，由默认九段规则 `carryNineRule CarryNineParams.default` 在深度 0 切出 9 个长度均为 3 的奇数块
-- [0,3,6,9,12,15,18,21,24,27]，深度 1 的 [0,9) 经途径二合法成块；其中 A = [0,3)、b = 块 3 和 块 4、B = [5,8)、c = 块 8。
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

def base033_d1 : AltSeq Int := ⟨segsOfPath path033_d1, by decide⟩
def zig033_d1 : Zigzag Int := ⟨base033_d1, by decide⟩
def ruleCNDef : BlockRule.{0} := carryNineRule CarryNineParams.default
def row033_d1 : CutChain base033_d1.items.length :=
  ⟨[0, 3, 6, 9, 12, 15, 18, 21, 24, 27], by decide, by decide, by decide⟩
def row033_d2 : CutChain base033_d1.items.length := ⟨[0, 27], by decide, by decide, by decide⟩
def tower033_cn : LevelTower ruleCNDef .firstSegment base033_d1 :=
  ⟨⟨[row033_d1, row033_d2], by decide⟩, by decide, by decide⟩

def xs033_cn := (((tower033_cn.stages?).get (by decide)).1[1]'(by decide)).1.items
def zA033_cn : Center Int := (Center.window? xs033_cn 0 3).get (by decide)
def zB033_cn : Center Int := (Center.window? xs033_cn 5 8).get (by decide)
def fin033_cn : Finished xs033_cn := ⟨0, 9, by decide, [zA033_cn, zB033_cn], by decide, by decide, by decide⟩

def led033_cn : StageLedger ruleCNDef 1 xs033_cn [0, 9] where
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

def cert033_cn (ys : List (Seg Int)) (ms : List Nat) : Option (StageLedger ruleCNDef 1 ys ms) :=
  if h : ys = xs033_cn then if hm : ms = [0, 9] then some (h ▸ hm ▸ led033_cn) else none else none

def decomp033_cn : Decomposition Int :=
  (Decomposition.ofTowerStage? tower033_cn 1 cert033_cn).get (by decide)

def trueJudge : StrengthJudge Int := fun _ _ _ _ => true

/-- 判例 3（`033:24-26` 深度 1 奇数三段块 `A+b+B+c` 数字化）：塔合法，八种连接段候选（C1 至 C8）在一买（cut = 9）处全部一致（买侧全真、卖侧全假）。 -/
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

#print axioms case054_d0_all_agree
#print axioms case054_d1_all_agree
#print axioms case033_d1_all_agree

end Research2555.Cases
