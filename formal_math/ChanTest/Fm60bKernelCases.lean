module

public import Chan.Proofs.CanonicalTowerHistory
public import Chan.Proofs.Fm10bExpandBranch
public import Chan.Audit.Cases.Fm85AuthorCases
public import Chan.Audit.Separation.Fm60bLegacyTally

/-!
# FM-60b：原典具名对象与双规则回归（#2757）

`sources/cases/fm60b/expect-contract/expect.jsonl` 的 E01、E01b、E02–E05：
`_N` 读数与规则无关；`_rC` 用规范进位；`_rS` 用目标深度为零的同级别规则。
两个规则各自验证规范塔存在与切点唯一。构造中补全的价格只为实现给定约束；
两套块界不自动等同于原文的两种分解，更不由块界反推作者标签。
-/

@[expose] public section

namespace ChanTest.Fm60bKernelCases

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.CanonicalTower.History
open Chan.Audit.Separation.Fm60bLegacyTally

/-- 规范进位实例：主干 `defaultCarryRule`（= `carryNineRule CarryNineParams.default`）。 -/
abbrev rC : BlockRule.{0} := defaultCarryRule.{0}
/-- 同级别实例，目标层深度 0；深度 0 不调用子规则（`localCanonical_sameLevel_zero_unique`）。 -/
abbrev rS : BlockRule.{0} := sameLevelRule 0 defaultCarryRule.{0}
abbrev pol : CoarseDirPolicy := .firstSegment

theorem rules_are_mainline :
    rC = carryNineRule CarryNineParams.default ∧
    rS = sameLevelRule 0 (carryNineRule CarryNineParams.default) := ⟨rfl, rfl⟩

/-! ## E01　FM60A-026 AS6（054:24[212:237]，硬证据；反事实 d1 > g2）：主线判否 -/

/-- g0、d1、g1、d2、g2，直接取 FM-85 的 `segs026Strict`（反事实 g2 = 1847 < d1 = 1848）。 -/
def b026cf : AltSeq Nat := ⟨Chan.Audit.Cases.Fm85AuthorCases.segs026Strict, by decide +kernel⟩

/-- 包络共端证书（FM-85 原件未附）。 -/
def z026cf : Zigzag Nat := ⟨b026cf, by decide +kernel⟩

def row026cf : CutChain b026cf.items.length :=
  ⟨[0, 3], by decide +kernel, by decide +kernel, by decide +kernel⟩

def t026cfC : LevelTower rC pol b026cf :=
  mkOneRowTower rC pol b026cf row026cf (by decide +kernel) (by decide +kernel)

def t026cfS : LevelTower rS pol b026cf :=
  mkOneRowTower rS pol b026cf row026cf (by decide +kernel) (by decide +kernel)

/-- E01，N。核为 [d1, g1]；第三段兼离开段的几何定位成立而正式三卖为假；两侧 `departureIndex?` 为 `none`，
中枢未破坏；旧扫描器在种子 0 归四段。判否的成因是判据第 2 条时序下界（离开段下标须不小于 `z.start + 3`），
与首个位置条款无关。 -/
theorem case026_as6_fourSeg_N :
    ((Center.window? b026cf.items 0 3).map fun z => (z.core.lo, z.core.hi)) = some (1848, 1849) ∧
    ((Center.window? b026cf.items 0 3).map fun z => z.thirdShapeAt .down b026cf.items 2) = some true ∧
    ((Center.window? b026cf.items 0 3).map fun z => z.firstShapeIndex? .down b026cf.items) = some (some 2) ∧
    ((Center.window? b026cf.items 0 3).map fun z => z.thirdSellAt b026cf.items 2) = some false ∧
    ((Center.window? b026cf.items 0 3).map fun z => z.departureIndex? .down b026cf.items) = some none ∧
    ((Center.window? b026cf.items 0 3).map fun z => z.departureIndex? .up b026cf.items) = some none ∧
    ((Center.window? b026cf.items 0 3).map fun z => z.destroyed b026cf.items) = some false ∧
    extRun b026cf.items 0 = 3 ∧
    legacyClassAt b026cf.items 0 = some .fourSeg ∧
    legacyTally b026cf.items = (0, 1, 0) ∧
    eventTally b026cf.items = (0, 1, 0) := by
  decide +kernel

/-- E01 附注，N。`thirdSellAt xs 3 = false` 平凡成立：段列只有 4 段，`xs[4]?` 为空，`thirdShapeAt` 在 3 处
读不到回试段；去掉首个位置条款的对照判据同样为假。它不检首个位置条款。 -/
theorem case026_as6_lateSlot_trivial_N :
    b026cf.items[4]? = none ∧
    ((Center.window? b026cf.items 0 3).map fun z => z.thirdSellAt b026cf.items 3) = some false ∧
    ((Center.window? b026cf.items 0 3).map fun z => thirdAtNoFirst z .down b026cf.items 3) = some false := by
  decide +kernel

/-- E01，R(rC)。主线块尾扫描器两档都不给切点；起点 0 的块尾只有 3，来自默认九段的单段脱核闭块，
不来自第三类事件（现行定义读数，「规范进位下块何时算完成」教义未裁）。 -/
theorem case026_as6_fourSeg_rC :
    firstBreakOrExpand? b026cf.items 0 true = none ∧
    firstBreakOrExpand? b026cf.items 0 false = none ∧
    rC.ends 0 b026cf.items [] 0 = [(3, 0)] := by
  decide +kernel

/-- E01，R(rS)。起点 0 的块尾只有 3（三段成核）。 -/
theorem case026_as6_fourSeg_rS :
    rS.ends 0 b026cf.items [] 0 = [(3, 0)] := by
  decide +kernel

/-- E01，R(rC)：局部规范塔存在，且一切局部规范塔切点都是 `[[0, 3]]`；深度 1 只有 1 段。 -/
theorem case026_as6_canonical_rC :
    (∃ a : LocalCanonicalDecomp rC pol b026cf, a.val.cuts = [[0, 3]]) ∧
    (∀ a : LocalCanonicalDecomp rC pol b026cf, a.val.cuts = [[0, 3]]) ∧
    (t026cfC.stages?.map fun p => p.2.items.length) = some 1 := by
  have hv : ValidDecomp t026cfC = true := by decide +kernel
  have hc : IsLocalCanonical t026cfC = true := by decide +kernel
  have hcut : t026cfC.cuts = [[0, 3]] := by decide +kernel
  have hlen : (t026cfC.stages?.map fun p => p.2.items.length) = some 1 := by decide +kernel
  exact ⟨⟨⟨t026cfC, hv, hc⟩, hcut⟩,
    fun a => sameCuts_of_localCanonical a.val t026cfC a.property.2 hc, hlen⟩

/-- E01，R(rS)：同上。 -/
theorem case026_as6_canonical_rS :
    (∃ a : LocalCanonicalDecomp rS pol b026cf, a.val.cuts = [[0, 3]]) ∧
    (∀ a : LocalCanonicalDecomp rS pol b026cf, a.val.cuts = [[0, 3]]) ∧
    (t026cfS.stages?.map fun p => p.2.items.length) = some 1 := by
  have hv : ValidDecomp t026cfS = true := by decide +kernel
  have hc : IsLocalCanonical t026cfS = true := by decide +kernel
  have hcut : t026cfS.cuts = [[0, 3]] := by decide +kernel
  have hlen : (t026cfS.stages?.map fun p => p.2.items.length) = some 1 := by decide +kernel
  exact ⟨⟨⟨t026cfS, hv, hc⟩, hcut⟩,
    fun a => sameCuts_of_localCanonical a.val t026cfS a.property.2 hc, hlen⟩

/-- E01b（N，合成的非交替段列，未断言可由规范塔生成）：E01 四段后接一个同向（向上）、整段在核下方的段。两个候选位置的向下几何定位
都成立；去掉首个位置条款的对照判据在 3 处为真，主线 `thirdSellAt … 3` 为假，中枢未破坏。首个位置条款
在这里真正起作用。 -/
def e01SameDir : List (Seg Nat) :=
  Chan.Audit.Cases.Fm85AuthorCases.segs026Strict ++
    [mkSegE .up 1846 1847 1846 1847 4 (by decide) (by decide) (by decide)]

theorem case026_as6_sameDirTail_firstSlot_N :
    altB e01SameDir = false ∧
    extRun e01SameDir 0 = 3 ∧
    ((Center.window? e01SameDir 0 3).map fun z => z.thirdShapeAt .down e01SameDir 2) = some true ∧
    ((Center.window? e01SameDir 0 3).map fun z => z.thirdShapeAt .down e01SameDir 3) = some true ∧
    ((Center.window? e01SameDir 0 3).map fun z => thirdAtNoFirst z .down e01SameDir 3) = some true ∧
    ((Center.window? e01SameDir 0 3).map fun z => z.thirdSellAt e01SameDir 3) = some false ∧
    ((Center.window? e01SameDir 0 3).map fun z => z.departureIndex? .down e01SameDir) = some none ∧
    ((Center.window? e01SameDir 0 3).map fun z => z.destroyed e01SameDir) = some false := by
  decide +kernel

/-- N：对一切以 E01 四段为前缀的段列（不要求交替），种子 0 的三段枢都未破坏。交替延拓上靠时序门与
几何判否；非交替延拓上靠首个位置条款（E01b）。 -/
theorem case026_as6_notDestroyed_allExtensions (ys : List (Seg Nat))
    (h : ys.take 4 = b026cf.items) :
    ((Center.window? ys 0 3).map fun z => z.destroyed ys) = some false := by
  have hys : ys = b026cf.items ++ ys.drop 4 := by
    rw [← h]; exact (List.take_append_drop 4 ys).symm
  obtain ⟨rest, rfl⟩ : ∃ rest, ys = b026cf.items ++ rest := ⟨ys.drop 4, hys⟩
  cases rest with
  | nil => decide +kernel
  | cons b rest => rfl

/-! ## E02　FM60A-026 AS5、AS7、AS8：g3 是第三类卖点，两种窗口同判 -/

/-- g0 至 g3，取 FM-85 `segs026` 的前 6 段；g2 = d1 为 AS1 字面。 -/
def b026g3 : AltSeq Nat := ⟨Chan.Audit.Cases.Fm85AuthorCases.segs026.take 6, by decide +kernel⟩

def z026g3 : Zigzag Nat := ⟨b026g3, by decide +kernel⟩

def row026g3C : CutChain b026g3.items.length :=
  ⟨[0, 5], by decide +kernel, by decide +kernel, by decide +kernel⟩

def row026g3S : CutChain b026g3.items.length :=
  ⟨[0, 3, 6], by decide +kernel, by decide +kernel, by decide +kernel⟩

def t026g3C : LevelTower rC pol b026g3 :=
  mkOneRowTower rC pol b026g3 row026g3C (by decide +kernel) (by decide +kernel)

def t026g3S : LevelTower rS pol b026g3 :=
  mkOneRowTower rS pol b026g3 row026g3S (by decide +kernel) (by decide +kernel)

/-- E02，N。d2g2、g2d3 各以单价位触核而延伸，最大延伸枢止于下标 5；离开段 g2d3（下标 4）、回试 d3g3 不触核，
正式三卖成立；后一式单价位中枢 [d1, g2] 同判（AS8；AS11「只要有重叠就是」由核 (1848, 1848) 覆盖）。
离开段 g2d3 同时是末覆盖段，这是 #2296 `thirdShapeAt` 的读法，不是作者字面。 -/
theorem case026_as5_g3ThirdSell_N :
    extRun b026g3.items 0 = 5 ∧
    ((Center.window? b026g3.items 0 5).map fun z => (z.core.lo, z.core.hi)) = some (1848, 1849) ∧
    ((Center.window? b026g3.items 0 5).map fun z => z.departureIndex? .down b026g3.items) = some (some 4) ∧
    ((Center.window? b026g3.items 0 5).map fun z => z.thirdSellAt b026g3.items 4) = some true ∧
    ((Center.window? b026g3.items 1 5).map fun z => (z.core.lo, z.core.hi)) = some (1848, 1848) ∧
    ((Center.window? b026g3.items 1 5).map fun z => z.departureIndex? .down b026g3.items) = some (some 4) ∧
    legacyClassAt b026g3.items 0 = some .formal ∧
    legacyClassAt b026g3.items 1 = some .formal ∧
    legacyTally b026g3.items = (2, 0, 0) ∧
    eventTally b026g3.items = (1, 0, 0) := by
  decide +kernel

/-- E02，N：rS 的两块 `[0,3)` 与 `[3,6)` 都成核且恰相接。054:38 中作者举例的两组是
`[1,4)` 与 `[4,7)`（见 FM-85 的 `case026_as9_adjacent_windows`）。这里只对照有无连接段，
不把六段前缀上的两个窗口当作作者的分组，也不据此裁定 AS9、AS10。 -/
theorem case026_as5_adjacentWindows_N :
    ((Center.window? b026g3.items 0 3).map fun z => z.stop) = some 3 ∧
    ((Center.window? b026g3.items 3 6).map fun z => z.start) = some 3 := by
  decide +kernel

/-- E02，R(rC)。 -/
theorem case026_as5_g3ThirdSell_rC :
    firstBreakOrExpand? b026g3.items 0 true = some (5, false) ∧
    rC.ends 0 b026g3.items [] 0 = [(5, 0)] := by
  decide +kernel

/-- E02，R(rS)。 -/
theorem case026_as5_g3ThirdSell_rS :
    rS.ends 0 b026g3.items [] 0 = [(3, 0)] := by
  decide +kernel

theorem case026_as5_canonical_rC :
    (∃ a : LocalCanonicalDecomp rC pol b026g3, a.val.cuts = [[0, 5]]) ∧
    (∀ a : LocalCanonicalDecomp rC pol b026g3, a.val.cuts = [[0, 5]]) ∧
    (t026g3C.stages?.map fun p => p.2.items.length) = some 1 := by
  have hv : ValidDecomp t026g3C = true := by decide +kernel
  have hc : IsLocalCanonical t026g3C = true := by decide +kernel
  have hcut : t026g3C.cuts = [[0, 5]] := by decide +kernel
  have hlen : (t026g3C.stages?.map fun p => p.2.items.length) = some 1 := by decide +kernel
  exact ⟨⟨⟨t026g3C, hv, hc⟩, hcut⟩,
    fun a => sameCuts_of_localCanonical a.val t026g3C a.property.2 hc, hlen⟩

theorem case026_as5_canonical_rS :
    (∃ a : LocalCanonicalDecomp rS pol b026g3, a.val.cuts = [[0, 3, 6]]) ∧
    (∀ a : LocalCanonicalDecomp rS pol b026g3, a.val.cuts = [[0, 3, 6]]) ∧
    (t026g3S.stages?.map fun p => p.2.items.length) = some 2 := by
  have hv : ValidDecomp t026g3S = true := by decide +kernel
  have hc : IsLocalCanonical t026g3S = true := by decide +kernel
  have hcut : t026g3S.cuts = [[0, 3, 6]] := by decide +kernel
  have hlen : (t026g3S.stages?.map fun p => p.2.items.length) = some 2 := by decide +kernel
  exact ⟨⟨⟨t026g3S, hv, hc⟩, hcut⟩,
    fun a => sameCuts_of_localCanonical a.val t026g3S a.property.2 hc, hlen⟩

/-! ## E03　第 54 课图到 g4：两个规则实例的块界分离（作者分解止于后续顶点） -/

/-- g0 至 g4 全长九点，取 FM-85 `segs026`（含 d2 = g4，AS1 字面）。 -/
def b054g4 : AltSeq Nat := ⟨Chan.Audit.Cases.Fm85AuthorCases.segs026, by decide +kernel⟩

def z054g4 : Zigzag Nat := ⟨b054g4, by decide +kernel⟩

def row054g4C : CutChain b054g4.items.length :=
  ⟨[0, 8], by decide +kernel, by decide +kernel, by decide +kernel⟩

def row054g4S : CutChain b054g4.items.length :=
  ⟨[0, 3, 6], by decide +kernel, by decide +kernel, by decide +kernel⟩

def t054g4C : LevelTower rC pol b054g4 :=
  mkOneRowTower rC pol b054g4 row054g4C (by decide +kernel) (by decide +kernel)

def t054g4S : LevelTower rS pol b054g4 :=
  mkOneRowTower rS pol b054g4 row054g4S (by decide +kernel) (by decide +kernel)

/-- E03，N。前枢 `[0,5)` 与后枢 `[5,8)` 的 Z 外缘关系为 `expansionDown`，两枢恰相接、没有连接段（对照 026 AS9）。 -/
theorem case054_g4_N :
    legacyTally b054g4.items = (2, 0, 0) ∧
    eventTally b054g4.items = (1, 0, 0) ∧
    ((Center.window? b054g4.items 0 5).bind fun z =>
      (Center.window? b054g4.items 5 8).map fun w => relPos z.zZone w.zZone) = some .expansionDown ∧
    ((Center.window? b054g4.items 0 5).map fun z => z.stop) = some 5 ∧
    ((Center.window? b054g4.items 5 8).map fun w => w.start) = some 5 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- E03，R(rC)。默认九段在下标 8（g4）经途径二升级；`confirmed` 是空历史（`past = []`）下 `BlockRule.confirmed`
的原始标志，不是「完成块」。作者两种分解所用前缀都长于 g4
（027 AS3、AS4：第三个括弧止于 g5；028 AS6：要到 g6）。 -/
theorem case054_g4_rC :
    rC.ends 0 b054g4.items [] 0 = [(5, 0), (8, 2)] ∧
    rC.confirmed 0 b054g4.items [] 0 8 = true := by
  decide +kernel

/-- E03，R(rS)。 -/
theorem case054_g4_rS :
    rS.ends 0 b054g4.items [] 0 = [(3, 0)] := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem case054_g4_canonical_rC :
    (∃ a : LocalCanonicalDecomp rC pol b054g4, a.val.cuts = [[0, 8]]) ∧
    (∀ a : LocalCanonicalDecomp rC pol b054g4, a.val.cuts = [[0, 8]]) ∧
    (t054g4C.stages?.map fun p => p.2.items.length) = some 1 := by
  have hv : ValidDecomp t054g4C = true := by decide +kernel
  have hc : IsLocalCanonical t054g4C = true := by decide +kernel
  have hcut : t054g4C.cuts = [[0, 8]] := by decide +kernel
  have hlen : (t054g4C.stages?.map fun p => p.2.items.length) = some 1 := by decide +kernel
  exact ⟨⟨⟨t054g4C, hv, hc⟩, hcut⟩,
    fun a => sameCuts_of_localCanonical a.val t054g4C a.property.2 hc, hlen⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem case054_g4_canonical_rS :
    (∃ a : LocalCanonicalDecomp rS pol b054g4, a.val.cuts = [[0, 3, 6]]) ∧
    (∀ a : LocalCanonicalDecomp rS pol b054g4, a.val.cuts = [[0, 3, 6]]) ∧
    (t054g4S.stages?.map fun p => p.2.items.length) = some 2 := by
  have hv : ValidDecomp t054g4S = true := by decide +kernel
  have hc : IsLocalCanonical t054g4S = true := by decide +kernel
  have hcut : t054g4S.cuts = [[0, 3, 6]] := by decide +kernel
  have hlen : (t054g4S.stages?.map fun p => p.2.items.length) = some 2 := by decide +kernel
  exact ⟨⟨⟨t054g4S, hv, hc⟩, hcut⟩,
    fun a => sameCuts_of_localCanonical a.val t054g4S a.property.2 hc, hlen⟩

/-! ## E04　FM60A-020 AS3、AS5、AS6（= 021 AS2、AS3）：1 分钟中枢 [4087, 4122]，56 只到 4077 -/

/-- 点 0 至 6。4122、4077、4015 为字面；p1 = 4087 由 AS3 与 AS6 推出（`case057_p1_forced`，已证）；
4122 指派给点 2 与点 4、4015 指派给点 3；p0 = 4130、p5 = 4050 是自由参数取值。 -/
def b057p6 : AltSeq Nat := ⟨prices [4130, 4087, 4122, 4015, 4122, 4050, 4077], by decide +kernel⟩

def z057p6 : Zigzag Nat := ⟨b057p6, by decide +kernel⟩

def row057p6C : CutChain b057p6.items.length :=
  ⟨[0, 5], by decide +kernel, by decide +kernel, by decide +kernel⟩

def row057p6S : CutChain b057p6.items.length :=
  ⟨[0, 3, 6], by decide +kernel, by decide +kernel, by decide +kernel⟩

def t057p6C : LevelTower rC pol b057p6 :=
  mkOneRowTower rC pol b057p6 row057p6C (by decide +kernel) (by decide +kernel)

def t057p6S : LevelTower rS pol b057p6 :=
  mkOneRowTower rS pol b057p6 row057p6S (by decide +kernel) (by decide +kernel)

/-- E04，N（该构造下的读数）。45 离开、56 回试，第三类卖点成立；45 同时是最大延伸枢的末覆盖段与离开段
（#2296 `thirdShapeAt` 读法，不是作者字面）。020 AS4 的次级别资格（45、56 需符合次级别要求，057:32 明述 56 内部为上下上）在深度 0
线段模型上主线未承载，未检。 -/
theorem case057_as5_thirdSell4077_N :
    extRun b057p6.items 1 = 4 ∧
    ((Center.window? b057p6.items 1 5).map fun z => z.departureIndex? .down b057p6.items) = some (some 4) ∧
    ((Center.window? b057p6.items 1 5).map fun z => z.thirdSellAt b057p6.items 4) = some true ∧
    legacyTally b057p6.items = (2, 0, 0) ∧
    eventTally b057p6.items = (1, 0, 0) := by
  decide +kernel

/-- E04，N：输入构造约束的复核（可满足性见证）。`[1,4)` 的核由 AS3 字面加指派构造，`[3,6)` 成核由 AS6 构造，
种子 0 的核依赖 p0 ≥ 4122（p0 < 4122 时为 [4087, p0]）。不作作者对齐的独立证据。 -/
theorem case057_as5_inputConstraints_N :
    ((Center.window? b057p6.items 1 4).map fun z => (z.core.lo, z.core.hi)) = some (4087, 4122) ∧
    ((Center.window? b057p6.items 3 6).map fun z => (z.core.lo, z.core.hi)) = some (4050, 4077) ∧
    ((Center.window? b057p6.items 0 3).map fun z => (z.core.lo, z.core.hi)) = some (4087, 4122) := by
  decide +kernel

/-- E04，R(rC)。默认九段从跳空进入段 01 起成核（作者从 12 起；#2487 前导段读法）。 -/
theorem case057_as5_thirdSell4077_rC :
    firstBreakOrExpand? b057p6.items 0 true = some (5, false) ∧
    rC.ends 0 b057p6.items [] 0 = [(5, 0)] := by
  decide +kernel

/-- E04，R(rS)。 -/
theorem case057_as5_thirdSell4077_rS :
    rS.ends 0 b057p6.items [] 0 = [(3, 0)] := by
  decide +kernel

theorem case057_as5_canonical_rC :
    (∃ a : LocalCanonicalDecomp rC pol b057p6, a.val.cuts = [[0, 5]]) ∧
    (∀ a : LocalCanonicalDecomp rC pol b057p6, a.val.cuts = [[0, 5]]) ∧
    (t057p6C.stages?.map fun p => p.2.items.length) = some 1 := by
  have hv : ValidDecomp t057p6C = true := by decide +kernel
  have hc : IsLocalCanonical t057p6C = true := by decide +kernel
  have hcut : t057p6C.cuts = [[0, 5]] := by decide +kernel
  have hlen : (t057p6C.stages?.map fun p => p.2.items.length) = some 1 := by decide +kernel
  exact ⟨⟨⟨t057p6C, hv, hc⟩, hcut⟩,
    fun a => sameCuts_of_localCanonical a.val t057p6C a.property.2 hc, hlen⟩

theorem case057_as5_canonical_rS :
    (∃ a : LocalCanonicalDecomp rS pol b057p6, a.val.cuts = [[0, 3, 6]]) ∧
    (∀ a : LocalCanonicalDecomp rS pol b057p6, a.val.cuts = [[0, 3, 6]]) ∧
    (t057p6S.stages?.map fun p => p.2.items.length) = some 2 := by
  have hv : ValidDecomp t057p6S = true := by decide +kernel
  have hc : IsLocalCanonical t057p6S = true := by decide +kernel
  have hcut : t057p6S.cuts = [[0, 3, 6]] := by decide +kernel
  have hlen : (t057p6S.stages?.map fun p => p.2.items.length) = some 2 := by decide +kernel
  exact ⟨⟨⟨t057p6S, hv, hc⟩, hcut⟩,
    fun a => sameCuts_of_localCanonical a.val t057p6S a.property.2 hc, hlen⟩

/-- N，参数化：对一切 p0 与一切 p5 < 4077，种子 1 的四段枢在下标 4 被破坏（AS5 的回归不依赖自由参数）。 -/
theorem case057_as5_departure_all (p0 p5 : Nat) (h5 : p5 < 4077) :
    ((Center.window? (prices [p0, 4087, 4122, 4015, 4122, p5, 4077]) 1 5).bind fun z =>
      z.departureIndex? .down (prices [p0, 4087, 4122, 4015, 4122, p5, 4077])) = some 4 := by
  have h1 : p5 ≤ 4122 := by omega
  have h2 : p5 < 4087 := by omega
  simp only [prices, List.zip, List.tail, List.zipWith, List.zipIdx, List.map, Center.window?,
    List.length, List.extract, List.drop, List.take]
  simp +decide [Center.seedBounds, Seg.ofBounds, Center.core,
    Center.departureIndex?, Center.thirdAt, Center.firstShapeIndex?, Center.thirdShapeAt, Center.stop,
    Center.cover, Center.thirdSellEvent, Center.leavesDown, overlaps, strictBelow, h5, h1, h2,
    Nat.not_lt.mpr h1, min_eq_left h5.le, max_eq_right h5.le]

/-- N：AS3 的核 [4087, 4122] 与 AS6 的 34、45、56 成核合起来，在主线成核定义下迫使点 1 取 4087、
点 3 不高于 4077。整理者推导，不是作者字面。 -/
theorem case057_p1_forced (p0 p1 p2 p3 p4 p5 : Nat)
    (hshape : p1 < p2 ∧ p3 < p2 ∧ p3 < p4 ∧ p5 < p4 ∧ p5 < 4077)
    (hAS3 : ((Center.window? (prices [p0, p1, p2, p3, p4, p5, 4077]) 1 4).map
      fun z => (z.core.lo, z.core.hi)) = some (4087, 4122))
    (hAS6 : (Center.window? (prices [p0, p1, p2, p3, p4, p5, 4077]) 3 6).isSome = true) :
    p1 = 4087 ∧ p3 ≤ 4077 := by
  obtain ⟨h12, h32, h34, h54, h5⟩ := hshape
  simp only [prices, List.zip, List.tail, List.zipWith, List.zipIdx,
    List.map, Center.window?, List.length, List.extract, List.drop, List.take] at hAS3 hAS6
  simp [Center.seedBounds, Seg.ofBounds, Center.core, h12, h34, h5,
    min_eq_left h12.le, max_eq_right h12.le, min_eq_right h32.le, max_eq_left h32.le,
    min_eq_left h34.le, max_eq_right h34.le, min_eq_right h54.le, max_eq_left h54.le,
    min_eq_left h5.le, max_eq_right h5.le] at hAS3 hAS6
  omega

/-! ## E05　FM60A-021 AS6（057:42[0:133]，硬证据）：十段 5 分钟中枢 [4015, 4122] -/

/-- 点 0 至 10。字面与指派同 E04；p7 = 4000、p8 = 4100、p9 = 4030、p10 = 4140 是自由参数取值。 -/
def b057 : AltSeq Nat :=
  ⟨prices [4130, 4087, 4122, 4015, 4122, 4050, 4077, 4000, 4100, 4030, 4140], by decide +kernel⟩

def z057 : Zigzag Nat := ⟨b057, by decide +kernel⟩

def row057C : CutChain b057.items.length :=
  ⟨[0, 8], by decide +kernel, by decide +kernel, by decide +kernel⟩

def row057S : CutChain b057.items.length :=
  ⟨[0, 3, 6, 9], by decide +kernel, by decide +kernel, by decide +kernel⟩

def t057C : LevelTower rC pol b057 :=
  mkOneRowTower rC pol b057 row057C (by decide +kernel) (by decide +kernel)

def t057S : LevelTower rS pol b057 :=
  mkOneRowTower rS pol b057 row057S (by decide +kernel) (by decide +kernel)

/-- 三块粗化凸包之交（无交时取 `none`）。 -/
def hullMeet3 (xs : List (Seg Nat)) (i j k l : Nat) : Option (Nat × Nat) := do
  let a ← BlockRule.coarsen xs i j pol
  let b ← BlockRule.coarsen xs j k pol
  let c ← BlockRule.coarsen xs k l pol
  let lo := max (max a.range.lo b.range.lo) c.range.lo
  let hi := min (min a.range.hi b.range.hi) c.range.hi
  if lo ≤ hi then some (lo, hi) else none

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
/-- E05，N。作者分组 `[1,4)`、`[4,7)`、`[7,10)` 的三块凸包之交恰为 [4015, 4122]（输入构造约束的复核）；
rS 的分组 `[0,3)`、`[3,6)`、`[6,9)` 的三块凸包之交为 [4015, 4100]。 -/
theorem case057_as6_tenSeg_N :
    hullMeet3 b057.items 1 4 7 10 = some (4015, 4122) ∧
    hullMeet3 b057.items 0 3 6 9 = some (4015, 4100) ∧
    legacyTally b057.items = (2, 0, 0) ∧
    eventTally b057.items = (1, 0, 0) := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
/-- E05，R(rC)。九段同核在种子 0、1 都不成立（56 不触 1 分钟核）；默认九段经途径二在 8 升级，规范块 `[0, 8)`。 -/
theorem case057_as6_tenSeg_rC :
    nineAt b057.items 0 = false ∧
    nineAt b057.items 1 = false ∧
    rC.ends 0 b057.items [] 0 = [(5, 0), (8, 2), (9, 1), (10, 1)] := by
  decide +kernel

/-- E05，R(rS)。三段一块，与作者从 1 起的分组错一位。 -/
theorem case057_as6_tenSeg_rS :
    rS.ends 0 b057.items [] 0 = [(3, 0)] := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem case057_as6_canonical_rC :
    (∃ a : LocalCanonicalDecomp rC pol b057, a.val.cuts = [[0, 8]]) ∧
    (∀ a : LocalCanonicalDecomp rC pol b057, a.val.cuts = [[0, 8]]) ∧
    (t057C.stages?.map fun p => p.2.items.length) = some 1 := by
  have hv : ValidDecomp t057C = true := by decide +kernel
  have hc : IsLocalCanonical t057C = true := by decide +kernel
  have hcut : t057C.cuts = [[0, 8]] := by decide +kernel
  have hlen : (t057C.stages?.map fun p => p.2.items.length) = some 1 := by decide +kernel
  exact ⟨⟨⟨t057C, hv, hc⟩, hcut⟩,
    fun a => sameCuts_of_localCanonical a.val t057C a.property.2 hc, hlen⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
/-- E05，R(rS)。rS 的顶层段列（3 段）上的三段窗口，其核为 [4015, 4100]；rS 不在深度 1 成块
（`sameLevelRule 0` 在深度 1 的 `rank` 恒为 `none`），这个核不是 rS 认定的 5 分钟中枢，不能与作者
[4015, 4122] 直接比较。顶层只有 3 段，旧扫描器在该层无命中。 -/
theorem case057_as6_canonical_rS :
    (∃ a : LocalCanonicalDecomp rS pol b057, a.val.cuts = [[0, 3, 6, 9]]) ∧
    (∀ a : LocalCanonicalDecomp rS pol b057, a.val.cuts = [[0, 3, 6, 9]]) ∧
    (t057S.stages?.map fun p => p.2.items.length) = some 3 ∧
    (t057S.stages?.bind fun p =>
      (Center.window? p.2.items 0 3).map fun z => (z.core.lo, z.core.hi)) = some (4015, 4100) ∧
    (t057S.stages?.map fun p => legacyTally p.2.items) = some (0, 0, 0) := by
  have hv : ValidDecomp t057S = true := by decide +kernel
  have hc : IsLocalCanonical t057S = true := by decide +kernel
  have hcut : t057S.cuts = [[0, 3, 6, 9]] := by decide +kernel
  have hlen : (t057S.stages?.map fun p => p.2.items.length) = some 3 := by decide +kernel
  have hz : (t057S.stages?.bind fun p =>
      (Center.window? p.2.items 0 3).map fun z => (z.core.lo, z.core.hi)) = some (4015, 4100) := by
    decide +kernel
  have ht : (t057S.stages?.map fun p => legacyTally p.2.items) = some (0, 0, 0) := by
    decide +kernel
  exact ⟨⟨⟨t057S, hv, hc⟩, hcut⟩,
    fun a => sameCuts_of_localCanonical a.val t057S a.property.2 hc, hlen, hz, ht⟩

/-- R(rC)，参数化、任意种子：只需 56 不触核（p5 < 4077 < 4087 = max p1 p3）与使核下沿为
`max p1 p3` 的形状前提；p7 至 p10 与 `min p2 p4 = 4122` 都不需要。 -/
theorem case057_as6_notNineAt_all (p0 p1 p2 p3 p4 p5 p7 p8 p9 p10 : Nat)
    (hshape : p1 < p0 ∧ p1 < p2 ∧ p3 < p2 ∧ p3 < p4 ∧ p5 < 4077)
    (hZD : max p1 p3 = 4087) (i : Nat) :
    nineAt (prices [p0, p1, p2, p3, p4, p5, 4077, p7, p8, p9, p10]) i = false := by
  obtain ⟨h10, h12, h32, h34, h5⟩ := hshape
  have hp5 : p5 < 4087 := by omega
  rcases i with _ | _ | i
  · simp only [nineAt, prices, List.zip, List.tail, List.zipWith, List.zipIdx, List.map, Center.window?,
      List.length, List.extract, List.drop, List.take]
    simp [Center.seedBounds, Seg.ofBounds, overlaps, min_eq_right h10.le, min_eq_left h12.le,
      min_eq_right h32.le, max_eq_left h10.le, max_eq_right h12.le, max_eq_left h32.le, hZD, le_min_iff,
      min_eq_left h5.le, max_eq_right h5.le]
  · simp only [nineAt, prices, List.zip, List.tail, List.zipWith, List.zipIdx, List.map, Center.window?,
      List.length, List.extract, List.drop, List.take]
    simp [Center.seedBounds, Seg.ofBounds, overlaps, min_eq_left h12.le, min_eq_right h32.le,
      min_eq_left h34.le, max_eq_right h12.le, max_eq_left h32.le, max_eq_right h34.le, hZD, le_min_iff,
      min_eq_left h5.le, max_eq_right h5.le]
  · simp [nineAt, Center.window?, prices]

end ChanTest.Fm60bKernelCases
