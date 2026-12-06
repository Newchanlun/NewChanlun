import Chan.Defs.Center.Center
import ChanExplore.Units2493.Interface
import ChanExplore.Units2493.Design1
import ChanExplore.Units2493.Design2
import ChanExplore.Units2493.ShapeAndRelation

/-!
# 票 #2493 第 3 项：C 项三类核心问题内核求值见证

本模块对以下三类输入在主干三条规则、设计一三条规则与设计二三条规则下进行
`decide +kernel` 内核求值，给出每条输入的：
- 第 0 层单元列（若未升层则给出第 0 层确定性行走结果）；
- 第 1 层段列（方向、区间 `[lo, hi]`）；
- 第 1 层是否成核（`firstSeedFrom` 与三段核区间 `[lo, hi]`）、上层形状三标志 `(alt, joined, noRev)` 及第 1 层进第 2 层的塔边列。

三类见证：
1. **扩展（C.1）**：`dExpOnly7`（#2476 七段见证）、`dPath2FailGe9`（#2476 九段途径二见证）、
   `exp10Strict`（十段双枢严格闭合见证）、`exp9Doctrine`（九段三段即脱核扩展见证）；
2. **前导段（C.2）**：`lead1Witness`（`1,0,3,2,3`，#2475 见证）、`lead1Closed6`（`1,0,3,2,3,0,1`，
   顺带揭露「单中枢配前后两连接 `[L, C, L]` 伪升层成核」问题）、
   `lead2RevAlt5` 与 `lead2ClosedAlt7`（两段前导段一般 `AltSeq` 见证；在 `Zigzag` 上两段前导已由
   `no_two_consecutive_nonseed_on_zigzag` 证为不可能）、
   `twoConnZigzag10`（`Zigzag` 上中枢后出现连续两段 `.conn` 的设计一 Z-5 见证）；
3. **九段（C.3）**：`k6Pure9`（同核九段，三组三段各自成核）与
   `k6LastFail9`（`0,2,0,2,0,3,2,3,0,1`，末组不成核九段见证）。
-/

namespace ChanExplore.Units2493.WitnessEval

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open ChanExplore.Units2493 ChanExplore.Units2493.Design1 ChanExplore.Units2493.Design2
open ChanExplore.Units2493.ShapeAndRelation

/-! ## 一、求值摘要结构与辅助函数 -/

/-- 单条段的可读摘要：`(方向, lo, hi)`。 -/
abbrev SegBrief := Dir × Nat × Nat

/-- 单条规则在给定输入上的内核求值摘要。 -/
structure EvalSummary where
  depth : Nat
  layer0Edges : List UnitEdge
  layer1Segs : List SegBrief
  layer1Seed : Option Nat
  layer1Core : Option (Nat × Nat)
  shapeFlags : Bool × Bool × Bool
  layer1TowerEdges : Option (List UnitEdge)
  deriving DecidableEq

def segBrief (s : Seg Nat) : SegBrief :=
  (s.dir, s.range.lo, s.range.hi)

def layer1CoreAt (xs : List (Seg Nat)) (i : Nat) : Option (Nat × Nat) :=
  (Chan.Defs.Center.window? xs i (i + 3)).map (fun z => (z.core.lo, z.core.hi))

def summarizeTower (a : AltSeq Nat) (walk0 : Option (List UnitEdge))
    (t : List (List UnitEdge × List (Seg Nat))) : EvalSummary :=
  match t with
  | [] =>
    { depth := 0
      layer0Edges := walk0.getD []
      layer1Segs := []
      layer1Seed := none
      layer1Core := none
      shapeFlags := (true, true, true)
      layer1TowerEdges := none }
  | (es0, up1) :: rest =>
    let seed1 := firstSeedFrom up1 0
    { depth := t.length
      layer0Edges := es0
      layer1Segs := up1.map segBrief
      layer1Seed := seed1
      layer1Core := seed1.bind (layer1CoreAt up1)
      shapeFlags := (alternatingBool up1, joinedBool up1, allUnitsNotReversedBool a.items es0)
      layer1TowerEdges := rest.head?.map Prod.fst }

def evalD1Summary (r : UnitRule.{0}) (a : AltSeq Nat) : EvalSummary :=
  summarizeTower a (execWalkUnit r 0 a.items [] 0 (a.items.length + 1)) (evalUnitTowerD1 r a)

def evalD2Summary (r : UnitRule.{0}) (a : AltSeq Nat) : EvalSummary :=
  summarizeTower a (execWalkUnit r 0 a.items [] 0 (a.items.length + 1)) (evalUnitTowerD2 r a)

/-- 主干三条规则第 0 层切点快照：`(sameLevel0, carryDefault, noCap)`。 -/
def evalMainTriple (a : AltSeq Nat) : List Nat × List Nat × List Nat :=
  ( evalMainLayer0 (sameLevelRule 0 (carryNineRule CarryNineParams.default)) a.items,
    evalMainLayer0 (carryNineRule CarryNineParams.default) a.items,
    evalMainLayer0 noCapRule a.items )

/-! ## 二、C 项输入见证定义 -/

/-- C.1 见证 2（#2476 9 段途径二扩展见证）：`[1,0,1,0,2,0,3,2,3,2]`。 -/
def dPath2FailGe9 : AltSeq Nat :=
  ⟨segsOfPrices [1, 0, 1, 0, 2, 0, 3, 2, 3, 2], by decide +kernel⟩

/-- C.1 见证 4（9 段三段即脱核扩展见证）：`s3` 跳过前核直接形成设计一 Z-5 连接段。 -/
def exp9Doctrine : AltSeq Nat :=
  ⟨segsOfPrices [0, 3, 2, 5, 4, 6, 4, 8, 7, 8], by decide +kernel⟩

/-- C.2 见证 4（7 段两段前导闭合一般 `AltSeq` 见证）：在 `lead2RevAlt5` 后补两段跳空三买闭合中枢。 -/
def lead2ClosedAlt7 : AltSeq Nat :=
  ⟨[ mkSeg .down 0 1 0 (by decide),
     mkSeg .up   2 3 1 (by decide),
     mkSeg .down 4 5 2 (by decide),
     mkSeg .up   4 5 3 (by decide),
     mkSeg .down 4 5 4 (by decide),
     mkSeg .up   6 7 5 (by decide),
     mkSeg .down 6 7 6 (by decide) ], by decide +kernel⟩

/-- C.2 补充见证（10 段 `Zigzag`）：虽无两段前导，但设计一 Z-5 跳过 `s4` 后因 `s5` 不成核产出两段连续连接。 -/
def twoConnZigzag10 : AltSeq Nat :=
  ⟨segsOfPrices [2, 0, 1, 0, 4, 2, 3, 0, 1, 0, 1], by decide +kernel⟩

/-- C.3 见证 2（末组不成核九段见证）：`[0,2,0,2,0,3,2,3,0,1]`。 -/
def k6LastFail9 : AltSeq Nat :=
  ⟨segsOfPrices [0, 2, 0, 2, 0, 3, 2, 3, 0, 1], by decide +kernel⟩

/-! ## 三、C.1 扩展内核求值定理 -/

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
/-- C.1.1：`dExpOnly7`（7 段）在主干、设计一、设计二上的完整内核求值。
设计二给出精确的「前枢 `[0,3)`、连接 `[3,4)`、后枢 `[4,7)`」，上层为共端交替折线并按普通三段重叠成核 `[0,1]`；
设计一因先吸收 `s3` 再 Z-5 跳过 `s4` 而破坏后枢，上层仅剩 2 段且不交替不成核。 -/
theorem eval_c1_dExpOnly7 :
    evalMainTriple dExpOnly7 = ([0, 3, 6], [0, 7], [0, 4]) ∧
    evalD1Summary (d1SameLevelRule 0 d1CarryRule) dExpOnly7 =
      { depth := 1
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 6, .center⟩]
        layer1Segs := [(.up, 0, 3), (.down, 0, 3)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD1Summary d1CarryRule dExpOnly7 =
      { depth := 1
        layer0Edges := [⟨0, 4, .center⟩, ⟨4, 5, .conn⟩]
        layer1Segs := [(.up, 0, 3), (.up, 0, 1)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (false, false, true)
        layer1TowerEdges := none } ∧
    evalD1Summary d1NoCapRule dExpOnly7 =
      { depth := 1
        layer0Edges := [⟨0, 4, .center⟩, ⟨4, 5, .conn⟩]
        layer1Segs := [(.up, 0, 3), (.up, 0, 1)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (false, false, true)
        layer1TowerEdges := none } ∧
    evalD2Summary (d2SameLevelRule 0 d2CarryRule) dExpOnly7 =
      { depth := 1
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 6, .center⟩]
        layer1Segs := [(.up, 0, 3), (.down, 0, 3)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD2Summary d2CarryRule dExpOnly7 =
      { depth := 2
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 4, .conn⟩, ⟨4, 7, .center⟩]
        layer1Segs := [(.up, 0, 3), (.down, 0, 3), (.up, 0, 1)]
        layer1Seed := some 0
        layer1Core := some (0, 1)
        shapeFlags := (true, true, true)
        layer1TowerEdges := some [⟨0, 3, .center⟩] } ∧
    evalD2Summary d2NoCapRule dExpOnly7 =
      { depth := 2
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 4, .conn⟩, ⟨4, 7, .center⟩]
        layer1Segs := [(.up, 0, 3), (.down, 0, 3), (.up, 0, 1)]
        layer1Seed := some 0
        layer1Core := some (0, 1)
        shapeFlags := (true, true, true)
        layer1TowerEdges := some [⟨0, 3, .center⟩] } := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
/-- C.1.2：`dPath2FailGe9`（#2476 九段途径二扩展见证）在主干、设计一、设计二上的完整内核求值。
设计二给出「前枢 `[0,5)`、连接 `[5,6)`、后枢 `[6,9)`」，上层为共端交替折线并成核 `[2,2]`；
设计一再次因吸收 `s5` 并 Z-5 跳过 `s6` 而破坏后枢，仅产 2 段且不交替、含逆向块。 -/
theorem eval_c1_dPath2FailGe9 :
    evalMainTriple dPath2FailGe9 = ([0, 3, 6, 9], [0, 9], [0, 6]) ∧
    evalD1Summary (d1SameLevelRule 0 d1CarryRule) dPath2FailGe9 =
      { depth := 1
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 6, .center⟩, ⟨6, 9, .center⟩]
        layer1Segs := [(.down, 0, 1), (.up, 0, 3), (.down, 2, 3)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD1Summary d1CarryRule dPath2FailGe9 =
      { depth := 1
        layer0Edges := [⟨0, 6, .center⟩, ⟨6, 7, .conn⟩]
        layer1Segs := [(.down, 0, 3), (.down, 2, 3)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (false, false, false)
        layer1TowerEdges := none } ∧
    evalD1Summary d1NoCapRule dPath2FailGe9 =
      { depth := 1
        layer0Edges := [⟨0, 6, .center⟩, ⟨6, 7, .conn⟩]
        layer1Segs := [(.down, 0, 3), (.down, 2, 3)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (false, false, false)
        layer1TowerEdges := none } ∧
    evalD2Summary (d2SameLevelRule 0 d2CarryRule) dPath2FailGe9 =
      { depth := 1
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 6, .center⟩, ⟨6, 9, .center⟩]
        layer1Segs := [(.down, 0, 1), (.up, 0, 3), (.down, 2, 3)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD2Summary d2CarryRule dPath2FailGe9 =
      { depth := 2
        layer0Edges := [⟨0, 5, .center⟩, ⟨5, 6, .conn⟩, ⟨6, 9, .center⟩]
        layer1Segs := [(.down, 0, 2), (.up, 0, 3), (.down, 2, 3)]
        layer1Seed := some 0
        layer1Core := some (2, 2)
        shapeFlags := (true, true, true)
        layer1TowerEdges := some [⟨0, 3, .center⟩] } ∧
    evalD2Summary d2NoCapRule dPath2FailGe9 =
      { depth := 2
        layer0Edges := [⟨0, 5, .center⟩, ⟨5, 6, .conn⟩, ⟨6, 9, .center⟩]
        layer1Segs := [(.down, 0, 2), (.up, 0, 3), (.down, 2, 3)]
        layer1Seed := some 0
        layer1Core := some (2, 2)
        shapeFlags := (true, true, true)
        layer1TowerEdges := some [⟨0, 3, .center⟩] } := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
/-- C.1.3：`exp10Strict`（10 段，前后枢均严格闭合）在主干、设计一、设计二上的完整内核求值。
设计一 `d1CarryRule` 在此也能产出 `[前枢, 连接, 后枢, 尾连接]` 且上层成核 `[0,1]`，
但因前枢 `[0,4)` 为偶数长导致上层方向为 `↑, ↑, ↓, ↓`（不交替、不共端、含逆向块）。 -/
theorem eval_c1_exp10Strict :
    evalMainTriple exp10Strict = ([0, 3, 6, 9], [0, 7], [0, 4, 9]) ∧
    evalD1Summary d1CarryRule exp10Strict =
      { depth := 2
        layer0Edges := [⟨0, 4, .center⟩, ⟨4, 5, .conn⟩, ⟨5, 9, .center⟩, ⟨9, 10, .conn⟩]
        layer1Segs := [(.up, 0, 3), (.up, 0, 1), (.down, 0, 5), (.down, 4, 5)]
        layer1Seed := some 0
        layer1Core := some (0, 1)
        shapeFlags := (false, false, false)
        layer1TowerEdges := some [⟨0, 3, .center⟩, ⟨3, 4, .conn⟩] } ∧
    evalD1Summary d1NoCapRule exp10Strict =
      { depth := 1
        layer0Edges := [⟨0, 4, .center⟩, ⟨4, 5, .conn⟩, ⟨5, 9, .center⟩, ⟨9, 10, .conn⟩]
        layer1Segs := [(.up, 0, 3), (.up, 0, 1), (.down, 0, 5), (.down, 4, 5)]
        layer1Seed := some 0
        layer1Core := some (0, 1)
        shapeFlags := (false, false, false)
        layer1TowerEdges := none } ∧
    evalD2Summary d2CarryRule exp10Strict =
      { depth := 2
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 4, .conn⟩, ⟨4, 8, .center⟩, ⟨8, 9, .conn⟩]
        layer1Segs := [(.up, 0, 3), (.down, 0, 3), (.up, 0, 1), (.up, 0, 5)]
        layer1Seed := some 0
        layer1Core := some (0, 1)
        shapeFlags := (false, false, true)
        layer1TowerEdges := some [⟨0, 4, .center⟩] } ∧
    evalD2Summary d2NoCapRule exp10Strict =
      { depth := 2
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 4, .conn⟩, ⟨4, 8, .center⟩, ⟨8, 9, .conn⟩]
        layer1Segs := [(.up, 0, 3), (.down, 0, 3), (.up, 0, 1), (.up, 0, 5)]
        layer1Seed := some 0
        layer1Core := some (0, 1)
        shapeFlags := (false, false, true)
        layer1TowerEdges := some [⟨0, 4, .center⟩] } := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
/-- C.1.4：`exp9Doctrine`（9 段，首核第 3 段即冲出核区间、`s3` 直接脱核）。
设计一 `d1CarryRule` 在此干净产出共端交替折线「前枢 `[0,3)`、连接 `[3,4)`、后枢 `[4,7)`、尾连接 `[7,8)`」，
上层按普通三单元重叠成核 `[4,5]`（层深 2）；设计二因 `s3` 未走 `thirdAt` 分支，直接切 `[0,3):C, [3,6):C, [6,7):L`。 -/
theorem eval_c1_exp9Doctrine :
    evalMainTriple exp9Doctrine = ([0, 3, 6, 9], [0, 3, 7], []) ∧
    evalD1Summary d1CarryRule exp9Doctrine =
      { depth := 2
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 4, .conn⟩, ⟨4, 7, .center⟩, ⟨7, 8, .conn⟩]
        layer1Segs := [(.up, 0, 5), (.down, 4, 5), (.up, 4, 8), (.down, 7, 8)]
        layer1Seed := some 0
        layer1Core := some (4, 5)
        shapeFlags := (true, true, true)
        layer1TowerEdges := some [⟨0, 3, .center⟩, ⟨3, 4, .conn⟩] } ∧
    evalD1Summary d1NoCapRule exp9Doctrine =
      { depth := 0
        layer0Edges := []
        layer1Segs := []
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD2Summary d2CarryRule exp9Doctrine =
      { depth := 2
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 6, .center⟩, ⟨6, 7, .conn⟩]
        layer1Segs := [(.up, 0, 5), (.down, 4, 6), (.up, 4, 8)]
        layer1Seed := some 0
        layer1Core := some (4, 5)
        shapeFlags := (true, false, true)
        layer1TowerEdges := some [⟨0, 3, .center⟩] } ∧
    evalD2Summary d2NoCapRule exp9Doctrine =
      { depth := 1
        layer0Edges := [⟨0, 3, .center⟩]
        layer1Segs := [(.up, 0, 5)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } := by
  decide +kernel

/-! ## 四、C.2 前导段内核求值定理 -/

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
/-- C.2.1：`lead1Witness`（`1,0,3,2,3`，#2475 见证）。
主干三条规则全为空；设计一仅同级别升层（`d1Carry`/`d1NoCap` 因中枢未闭合而留在第 0 层行走 `[[0,1):L]` 不升层）；
设计二三条规则全部产出 `[⟨0,1,.conn⟩, ⟨1,4,.center⟩]`，上层为共端交替两段。 -/
theorem eval_c2_lead1Witness :
    evalMainTriple lead1Witness = ([], [], []) ∧
    evalD1Summary (d1SameLevelRule 0 d1CarryRule) lead1Witness =
      { depth := 1
        layer0Edges := [⟨0, 1, .conn⟩, ⟨1, 4, .center⟩]
        layer1Segs := [(.down, 0, 1), (.up, 0, 3)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD1Summary d1CarryRule lead1Witness =
      { depth := 0
        layer0Edges := [⟨0, 1, .conn⟩]
        layer1Segs := []
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD1Summary d1NoCapRule lead1Witness =
      { depth := 0
        layer0Edges := [⟨0, 1, .conn⟩]
        layer1Segs := []
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD2Summary (d2SameLevelRule 0 d2CarryRule) lead1Witness =
      { depth := 1
        layer0Edges := [⟨0, 1, .conn⟩, ⟨1, 4, .center⟩]
        layer1Segs := [(.down, 0, 1), (.up, 0, 3)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD2Summary d2CarryRule lead1Witness =
      { depth := 1
        layer0Edges := [⟨0, 1, .conn⟩, ⟨1, 4, .center⟩]
        layer1Segs := [(.down, 0, 1), (.up, 0, 3)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD2Summary d2NoCapRule lead1Witness =
      { depth := 1
        layer0Edges := [⟨0, 1, .conn⟩, ⟨1, 4, .center⟩]
        layer1Segs := [(.down, 0, 1), (.up, 0, 3)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
/-- C.2.2：`lead1Closed6`（`1,0,3,2,3,0,1`）完整内核求值，同时暴露「单中枢伪升层」结构风险：
设计二 `d2Carry`/`d2NoCap` 产出 `[⟨0,1,.conn⟩, ⟨1,4,.center⟩, ⟨4,5,.conn⟩]`（第 0 层仅 1 个中枢），
但因粗化擦除了 `UnitKind`，这 3 个上层段重叠于 `[0,1]`，导致第 1 层竟直接成核并进第 2 层（`L, C, L` 伪升级）。 -/
theorem eval_c2_lead1Closed6_and_spurious_upgrade :
    evalMainTriple lead1Closed6 = ([], [0, 5], [0, 5]) ∧
    evalD1Summary (d1SameLevelRule 0 d1CarryRule) lead1Closed6 =
      { depth := 1
        layer0Edges := [⟨0, 1, .conn⟩, ⟨1, 4, .center⟩]
        layer1Segs := [(.down, 0, 1), (.up, 0, 3)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD1Summary d1CarryRule lead1Closed6 =
      { depth := 1
        layer0Edges := [⟨0, 1, .conn⟩, ⟨1, 5, .center⟩, ⟨5, 6, .conn⟩]
        layer1Segs := [(.down, 0, 1), (.up, 0, 3), (.up, 0, 1)]
        layer1Seed := some 0
        layer1Core := some (0, 1)
        shapeFlags := (false, false, true)
        layer1TowerEdges := none } ∧
    evalD1Summary d1NoCapRule lead1Closed6 =
      { depth := 1
        layer0Edges := [⟨0, 1, .conn⟩, ⟨1, 5, .center⟩, ⟨5, 6, .conn⟩]
        layer1Segs := [(.down, 0, 1), (.up, 0, 3), (.up, 0, 1)]
        layer1Seed := some 0
        layer1Core := some (0, 1)
        shapeFlags := (false, false, true)
        layer1TowerEdges := none } ∧
    evalD2Summary (d2SameLevelRule 0 d2CarryRule) lead1Closed6 =
      { depth := 1
        layer0Edges := [⟨0, 1, .conn⟩, ⟨1, 4, .center⟩]
        layer1Segs := [(.down, 0, 1), (.up, 0, 3)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD2Summary d2CarryRule lead1Closed6 =
      { depth := 2
        layer0Edges := [⟨0, 1, .conn⟩, ⟨1, 4, .center⟩, ⟨4, 5, .conn⟩]
        layer1Segs := [(.down, 0, 1), (.up, 0, 3), (.down, 0, 3)]
        layer1Seed := some 0
        layer1Core := some (0, 1)
        shapeFlags := (true, true, true)
        layer1TowerEdges := some [⟨0, 3, .center⟩] } ∧
    evalD2Summary d2NoCapRule lead1Closed6 =
      { depth := 2
        layer0Edges := [⟨0, 1, .conn⟩, ⟨1, 4, .center⟩, ⟨4, 5, .conn⟩]
        layer1Segs := [(.down, 0, 1), (.up, 0, 3), (.down, 0, 3)]
        layer1Seed := some 0
        layer1Core := some (0, 1)
        shapeFlags := (true, true, true)
        layer1TowerEdges := some [⟨0, 3, .center⟩] } := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
/-- C.2.3：两段前导段见证 `lead2RevAlt5`（开放）与 `lead2ClosedAlt7`（闭合）。
由 `no_two_consecutive_nonseed_on_zigzag` 知共端折线不存在两段前导，故此类输入必为非共端 `AltSeq`（如上层输出）。
设计一逐段产出两个单段 `.conn`，保持交替且无逆向；设计二合并为 2 段 `.conn`，导致不交替且逆向。 -/
theorem eval_c2_lead2_witnesses :
    evalMainTriple lead2RevAlt5 = ([], [], []) ∧
    evalD1Summary (d1SameLevelRule 0 d1CarryRule) lead2RevAlt5 =
      { depth := 1
        layer0Edges := [⟨0, 1, .conn⟩, ⟨1, 2, .conn⟩, ⟨2, 5, .center⟩]
        layer1Segs := [(.down, 0, 1), (.up, 2, 3), (.down, 4, 5)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, false, true)
        layer1TowerEdges := none } ∧
    evalD1Summary d1CarryRule lead2RevAlt5 =
      { depth := 0
        layer0Edges := [⟨0, 1, .conn⟩, ⟨1, 2, .conn⟩]
        layer1Segs := []
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD2Summary (d2SameLevelRule 0 d2CarryRule) lead2RevAlt5 =
      { depth := 1
        layer0Edges := [⟨0, 2, .conn⟩, ⟨2, 5, .center⟩]
        layer1Segs := [(.down, 0, 3), (.down, 4, 5)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (false, false, false)
        layer1TowerEdges := none } ∧
    evalD2Summary d2CarryRule lead2RevAlt5 =
      { depth := 1
        layer0Edges := [⟨0, 2, .conn⟩, ⟨2, 5, .center⟩]
        layer1Segs := [(.down, 0, 3), (.down, 4, 5)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (false, false, false)
        layer1TowerEdges := none } ∧
    evalMainTriple lead2ClosedAlt7 = ([], [0, 5], [0, 5]) ∧
    evalD1Summary d1CarryRule lead2ClosedAlt7 =
      { depth := 1
        layer0Edges := [⟨0, 1, .conn⟩, ⟨1, 2, .conn⟩, ⟨2, 5, .center⟩, ⟨5, 6, .conn⟩]
        layer1Segs := [(.down, 0, 1), (.up, 2, 3), (.down, 4, 5), (.up, 6, 7)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, false, true)
        layer1TowerEdges := none } ∧
    evalD1Summary d1NoCapRule lead2ClosedAlt7 =
      { depth := 1
        layer0Edges := [⟨0, 1, .conn⟩, ⟨1, 2, .conn⟩, ⟨2, 5, .center⟩, ⟨5, 6, .conn⟩]
        layer1Segs := [(.down, 0, 1), (.up, 2, 3), (.down, 4, 5), (.up, 6, 7)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, false, true)
        layer1TowerEdges := none } ∧
    evalD2Summary d2CarryRule lead2ClosedAlt7 =
      { depth := 1
        layer0Edges := [⟨0, 2, .conn⟩, ⟨2, 5, .center⟩]
        layer1Segs := [(.down, 0, 3), (.down, 4, 5)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (false, false, false)
        layer1TowerEdges := none } ∧
    evalD2Summary d2NoCapRule lead2ClosedAlt7 =
      { depth := 1
        layer0Edges := [⟨0, 2, .conn⟩, ⟨2, 5, .center⟩, ⟨5, 6, .conn⟩]
        layer1Segs := [(.down, 0, 3), (.down, 4, 5), (.up, 6, 7)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (false, false, false)
        layer1TowerEdges := none } := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
/-- C.2.4：`twoConnZigzag10`（10 段 `Zigzag`）见证设计一在中枢之后可出现连续两个 `.conn`（Z-5 跳过 + 后继不成核），
且单中枢配两连续连接 `[C, L, L]` 同样在第 1 层成核 `[2,3]`。 -/
theorem eval_c2_twoConnZigzag10 :
    evalD1Summary d1CarryRule twoConnZigzag10 =
      { depth := 1
        layer0Edges := [⟨0, 4, .center⟩, ⟨4, 5, .conn⟩, ⟨5, 6, .conn⟩]
        layer1Segs := [(.down, 0, 4), (.down, 2, 4), (.up, 2, 3)]
        layer1Seed := some 0
        layer1Core := some (2, 3)
        shapeFlags := (false, false, false)
        layer1TowerEdges := none } ∧
    evalD2Summary d2CarryRule twoConnZigzag10 =
      { depth := 2
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 4, .conn⟩, ⟨4, 7, .center⟩, ⟨7, 10, .center⟩]
        layer1Segs := [(.down, 0, 2), (.up, 0, 4), (.down, 0, 4), (.up, 0, 1)]
        layer1Seed := some 0
        layer1Core := some (0, 2)
        shapeFlags := (true, true, true)
        layer1TowerEdges := some [⟨0, 4, .center⟩] } := by
  decide +kernel

/-! ## 五、C.3 九段内核求值定理 -/

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
/-- C.3.1：`k6Pure9`（同核 9 段，三组三段均成核）。
主干默认九段给单个 `[0,9]` 块（上层仅 1 段不成核）；
设计一同级别与默认九段、设计二同级别与默认九段全部切为 `[0,3):C, [3,6):C, [6,9):C]`，
上层为共端交替 3 段且按普通三段重叠成核 `[0,1]`；设计二默认九段以开放前沿块直接进第 2 层。 -/
theorem eval_c3_k6Pure9 :
    evalMainTriple k6Pure9 = ([0, 3, 6, 9], [0, 9], []) ∧
    evalD1Summary (d1SameLevelRule 0 d1CarryRule) k6Pure9 =
      { depth := 1
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 6, .center⟩, ⟨6, 9, .center⟩]
        layer1Segs := [(.up, 0, 1), (.down, 0, 1), (.up, 0, 1)]
        layer1Seed := some 0
        layer1Core := some (0, 1)
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD1Summary d1CarryRule k6Pure9 =
      { depth := 1
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 6, .center⟩, ⟨6, 9, .center⟩]
        layer1Segs := [(.up, 0, 1), (.down, 0, 1), (.up, 0, 1)]
        layer1Seed := some 0
        layer1Core := some (0, 1)
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD1Summary d1NoCapRule k6Pure9 =
      { depth := 0
        layer0Edges := []
        layer1Segs := []
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD2Summary (d2SameLevelRule 0 d2CarryRule) k6Pure9 =
      { depth := 1
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 6, .center⟩, ⟨6, 9, .center⟩]
        layer1Segs := [(.up, 0, 1), (.down, 0, 1), (.up, 0, 1)]
        layer1Seed := some 0
        layer1Core := some (0, 1)
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD2Summary d2CarryRule k6Pure9 =
      { depth := 2
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 6, .center⟩, ⟨6, 9, .center⟩]
        layer1Segs := [(.up, 0, 1), (.down, 0, 1), (.up, 0, 1)]
        layer1Seed := some 0
        layer1Core := some (0, 1)
        shapeFlags := (true, true, true)
        layer1TowerEdges := some [⟨0, 3, .center⟩] } ∧
    evalD2Summary d2NoCapRule k6Pure9 =
      { depth := 1
        layer0Edges := [⟨0, 9, .center⟩]
        layer1Segs := [(.up, 0, 1)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
/-- C.3.2：`k6LastFail9`（`0,2,0,2,0,3,2,3,0,1`，末组不成核九段见证）。
- 主干默认九段给单个 `[0,9]` 块；
- 设计一 `d1CarryRule` 因第 3 组重算发现 `[6,9)` 不成核，切出 `[0,3):C, [3,6):C, [6,7):L]`，
  遗弃末尾 `s7, s8`，上层核缩为单点 `[2,2]`；
- 设计二 `d2CarryRule` 把不成核末组记为 3 段连接 `[6,9):L`，完整覆盖 9 段，
  上层段列 `[0,2]↑, [0,3]↓, [0,3]↑` 按普通三单元重叠构成完整核 `[0,2]` 并进第 2 层（但 `[6,9):L` 逆向）。 -/
theorem eval_c3_k6LastFail9 :
    evalMainTriple k6LastFail9 = ([0, 3, 6], [0, 9], []) ∧
    evalD1Summary (d1SameLevelRule 0 d1CarryRule) k6LastFail9 =
      { depth := 1
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 6, .center⟩, ⟨6, 7, .conn⟩]
        layer1Segs := [(.up, 0, 2), (.down, 0, 3), (.up, 2, 3)]
        layer1Seed := some 0
        layer1Core := some (2, 2)
        shapeFlags := (true, false, true)
        layer1TowerEdges := none } ∧
    evalD1Summary d1CarryRule k6LastFail9 =
      { depth := 1
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 6, .center⟩, ⟨6, 7, .conn⟩]
        layer1Segs := [(.up, 0, 2), (.down, 0, 3), (.up, 2, 3)]
        layer1Seed := some 0
        layer1Core := some (2, 2)
        shapeFlags := (true, false, true)
        layer1TowerEdges := none } ∧
    evalD1Summary d1NoCapRule k6LastFail9 =
      { depth := 0
        layer0Edges := []
        layer1Segs := []
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD2Summary (d2SameLevelRule 0 d2CarryRule) k6LastFail9 =
      { depth := 1
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 6, .center⟩]
        layer1Segs := [(.up, 0, 2), (.down, 0, 3)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, false, true)
        layer1TowerEdges := none } ∧
    evalD2Summary d2CarryRule k6LastFail9 =
      { depth := 2
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 6, .center⟩, ⟨6, 9, .conn⟩]
        layer1Segs := [(.up, 0, 2), (.down, 0, 3), (.up, 0, 3)]
        layer1Seed := some 0
        layer1Core := some (0, 2)
        shapeFlags := (true, false, false)
        layer1TowerEdges := some [⟨0, 3, .center⟩] } ∧
    evalD2Summary d2NoCapRule k6LastFail9 =
      { depth := 1
        layer0Edges := [⟨0, 9, .center⟩]
        layer1Segs := [(.up, 0, 3)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } := by
  decide +kernel

end ChanExplore.Units2493.WitnessEval
