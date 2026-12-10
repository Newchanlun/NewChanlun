module

public import Chan.Proofs.CanonicalTowerHistory
public import Chan.Proofs.CenterBasics
public import Chan.Proofs.AltBasics
public import Chan.Proofs.OrderIntervals
public import Chan.Proofs.Fm10bExpandBranch

/-!
# WF1R60RevMTally（FM-60b #2757 修订合稿，非起草方）：旧扫描器与统计口径（候选，不冻结）

本机修订草稿，不入库，不冻结。取代起草件 `Scratch/WF1R60Stats.lean`；起草件原文不改。

入库目标（候选）：`formal_math/Chan/Audit/Separation/Fm60bLegacyTally.lean`，audit 角色，
先例 `Chan.Audit.Separation.Fm80UpperScan`（旧扫描器加定理，模块在 Audit/Separation，导入
`Chan.Proofs.Fm10bExpandBranch`）。本草稿直接用目标命名空间书写；Scratch 文件不被任何模块导入。
`Chan/Proofs` 不导入 `Chan/Audit`，所以定义与（证完后的）定理同放本模块。

内容：

1. 冻结 C 提交 `dd0266900f` 的扩展判定：`expandsWithAtDd02` 读全包络 `zone`，
   主干 `expandsWith` 已改读 `zZone`。块尾扫描器 `firstBreakOrExpandAtDd02?` 与其辅助定义一起冻结；
   起草件「逐字重述」的漂移以否定见证保留（`draftCopy_ne_dd02_V4_2`）。
2. `legacyScanHit?`：旧扫描器 T 档的结构化首个命中，复用主干 `ScanHit`（`branch = .viaThird`）。
3. 按种子分类 `classifyHit`、`legacyTally`；逐类主线读数检查 `mainlineAgrees`；
   事件级（按 `(k, side)`）分类 `eventClass`、`eventTally`：存在种子归一致即一致。
4. 基底形状三布尔：严格价向、真实端价相接（`exit = entry`）、包络端点相接（`zigzagB`，即 `Zigzag`）。
   S2 的深度 0 回归闸只认 `zigzagB`。
5. N 型命题（不涉规则，对一切线序 `P`）：`dd02_T_eq_legacyScanHit`、`legacyClass_ne_other` 已证；
   `legacy_formal_iff_departure`（主定理）和相应的种子、事件及折线计数现已证。

所依赖的受锁定义（锁哈希见 `statement-lock.json`，基线 1003df70fb）：`Chan.Defs.Center.window?`、
`Chan.Defs.Level.extRun`、`Chan.Defs.Center.extendsWith`、`Chan.Defs.Center.leavesUp`、
`Chan.Defs.Center.leavesDown`、`Chan.Defs.Center.thirdBuyEvent`、`Chan.Defs.Center.thirdSellEvent`、
`Chan.Defs.Level.firstSeedFrom`、`Chan.Defs.Order.relPos`、`Chan.Defs.Center.zone`；
主线读数另依赖 `Chan.Defs.Center.thirdAt`、`departureIndex?`、`firstShapeIndex?`、`thirdShapeAt`。
-/

@[expose] public section

namespace Chan.Audit.Separation.Fm60bLegacyTally

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.Fm10bExpandBranch

section Defs
variable {P : Type _} [LinearOrder P]

/-! ## 一、C 提交 `dd0266900f` 的扩展判定与块尾扫描器（冻结） -/

/-- C 提交 `dd0266900f` 的 `expandsWith`：读全包络 `zone`。主干现读 `zZone`。 -/
def expandsWithAtDd02 (z next : Center P) : Bool :=
  match relPos z.zone next.zone with
  | .expansionUp | .expansionDown => true
  | _ => false

/-- C 提交的 `hasExpansionAfter`：函数体与主干相同，只把 `expandsWith` 换成冻结版。 -/
def hasExpansionAfterAtDd02 (xs : List (Seg P)) (z : Center P) (k : Nat) : Bool :=
  match firstSeedFrom xs (k + 1) with
  | none => false
  | some n => (List.range (extRun xs n - 2)).any fun extra =>
    (Center.window? xs n (n + 3 + extra)).any (expandsWithAtDd02 z)

/-- C 提交块尾扫描器的函数体（`git show dd0266900f:formal_math/Chan/Defs/Level/CarryNine.lean`
第 85–104 行），扩展判定 `hasExp` 作参数。第三类分支用内联几何，不调 `thirdAt`。 -/
def firstBreakOrExpandDd02With? (hasExp : List (Seg P) → Center P → Nat → Bool)
    (xs : List (Seg P)) (seed : Nat) (requireThird : Bool) : Option (Nat × Bool) := do
  let z ← Center.window? xs seed (seed + extRun xs seed)
  let next ← xs[z.stop]?
  if decide (z.extendsWith next) then none else
    let start := z.stop - 1
    ((List.range (xs.length - start)).map (start + ·)).findSome? fun k => do
      let leave ← xs[k]?
      let back ← xs[k+1]?
      let (crosses, gap, third) := match back.dir.flip with
        | .up => (decide (z.core.hi < leave.range.hi), decide (z.leavesUp leave),
            decide (z.thirdBuyEvent leave back))
        | .down => (decide (leave.range.lo < z.core.lo), decide (z.leavesDown leave),
            decide (z.thirdSellEvent leave back))
      let cutEnd := if gap then k else k + 1
      if third then some (cutEnd, hasExp xs z k)
      else if !requireThird && crosses && hasExp xs z k then some (cutEnd, true)
      else none

/-- C 提交 `dd0266900f` 的块尾扫描器，辅助定义全部按该提交冻结。只作对照基准，不是主线定义。 -/
def firstBreakOrExpandAtDd02? (xs : List (Seg P)) (seed : Nat) (requireThird : Bool) :
    Option (Nat × Bool) :=
  firstBreakOrExpandDd02With? hasExpansionAfterAtDd02 xs seed requireThird

/-! ## 二、旧扫描器 T 档的结构化命中与按种子分类 -/

/-- 旧扫描器 T 档（`requireThird = true`）自 `z.stop - 1` 起的首个第三类命中，复用主干 `ScanHit`：
`z` 是种子 `seed` 的最大延伸枢，`k` 是离开段下标，`side` 是离开侧，`cutEnd`、`hasExp` 与
`firstBreakOrExpandAtDd02? xs seed true` 的输出同义（`dd02_T_eq_legacyScanHit`，已证），`branch` 恒为 `.viaThird`。 -/
def legacyScanHit? (xs : List (Seg P)) (seed : Nat) : Option (ScanHit P) := do
  let z ← Center.window? xs seed (seed + extRun xs seed)
  let next ← xs[z.stop]?
  if decide (z.extendsWith next) then none else
    let start := z.stop - 1
    ((List.range (xs.length - start)).map (start + ·)).findSome? fun k => do
      let leave ← xs[k]?
      let back ← xs[k+1]?
      let side := back.dir.flip
      let (gap, third) := match side with
        | .up => (decide (z.leavesUp leave), decide (z.thirdBuyEvent leave back))
        | .down => (decide (z.leavesDown leave), decide (z.thirdSellEvent leave back))
      if third then
        some ⟨z, k, side, if gap then k else k + 1, hasExpansionAfterAtDd02 xs z k, .viaThird⟩
      else none

/-- 旧命中的分类；`other` 不可达（`legacyClass_ne_other`，已证），只为全函数保留。 -/
inductive LegacyClass where
  | formal | fourSeg | nonCandidate | other
  deriving DecidableEq, Repr

/-- #2296 裁定书第八节 G-5 差分口径：四段（`k = z.start + 2`）、非候选位置（`k > z.stop`）、
一致（`z.start + 3 ≤ k ≤ z.stop`）。只计 T 档命中；F 档扩展分支的命中不计。 -/
def classifyHit (z : Center P) (k : Nat) : LegacyClass :=
  if k = z.start + 2 then .fourSeg
  else if z.stop < k then .nonCandidate
  else if z.start + 3 ≤ k then .formal
  else .other

def legacyClassAt (xs : List (Seg P)) (n : Nat) : Option LegacyClass :=
  (legacyScanHit? xs n).map fun h => classifyHit h.z h.k

/-- 按种子计的类计数。 -/
def classCount (xs : List (Seg P)) (c : LegacyClass) : Nat :=
  ((List.range xs.length).filter fun n => legacyClassAt xs n == some c).length

/-- 按种子计：（一致，四段，非候选）。同一离开段被多个种子命中时重复计，且含主线从其他种子接受的离开段。 -/
def legacyTally (xs : List (Seg P)) : Nat × Nat × Nat :=
  (classCount xs .formal, classCount xs .fourSeg, classCount xs .nonCandidate)

/-! ## 三、逐类主线读数检查（定义恒等式，数据层只检执行体） -/

/-- 一致类：`thirdAt` 为真且 `departureIndex?` 取同一下标。四段类：`thirdAt` 为假且两侧
`departureIndex?` 都是 `none`。非候选类：`thirdAt` 为假且主线 T 档扫描器不在该下标命中。 -/
def mainlineAgrees (xs : List (Seg P)) (n : Nat) (h : ScanHit P) : Bool :=
  match classifyHit h.z h.k with
  | .formal => h.z.thirdAt h.side xs h.k && h.z.departureIndex? h.side xs == some h.k
  | .fourSeg => !(h.z.thirdAt h.side xs h.k) &&
      (h.z.departureIndex? .up xs).isNone && (h.z.departureIndex? .down xs).isNone
  | .nonCandidate => !(h.z.thirdAt h.side xs h.k) &&
      (scanHitB? xs n true).all fun m => decide (m.k ≠ h.k)
  | .other => false

/-- 主线读数与分类不符的种子数。 -/
def mainlineViolations (xs : List (Seg P)) : Nat :=
  ((List.range xs.length).filter fun n =>
    match legacyScanHit? xs n with
    | none => false
    | some h => !(mainlineAgrees xs n h)).length

/-! ## 四、事件级分类（按 `(k, side)` 去重） -/

/-- 全部种子的旧命中事件 `(k, side)`，按首次出现去重。 -/
def legacyEvents (xs : List (Seg P)) : List (Nat × Dir) :=
  ((List.range xs.length).filterMap fun n =>
    (legacyScanHit? xs n).map fun h => (h.k, h.side)).foldl
    (fun acc e => if acc.contains e then acc else acc ++ [e]) []

/-- 命中事件 `e` 的各种子分类，按种子升序。 -/
def eventClasses (xs : List (Seg P)) (e : Nat × Dir) : List LegacyClass :=
  (List.range xs.length).filterMap fun n => (legacyScanHit? xs n).bind fun h =>
    if h.k = e.1 ∧ h.side = e.2 then some (classifyHit h.z h.k) else none

/-- 事件级分类：存在种子归一致即一致（等价于存在种子的最大延伸枢 `departureIndex? side = some k`，
见 `eventClass_formal_iff`）；否则存在种子归四段即四段；否则非候选。 -/
def eventClass (xs : List (Seg P)) (e : Nat × Dir) : LegacyClass :=
  let cs := eventClasses xs e
  if cs.contains .formal then .formal
  else if cs.contains .fourSeg then .fourSeg
  else .nonCandidate

/-- 「取最小种子」去重（不采用；否证见 `dedupe_minSeed_disagrees`）。 -/
def minSeedClass? (xs : List (Seg P)) (e : Nat × Dir) : Option LegacyClass :=
  (eventClasses xs e).head?

/-- 事件级计数：（一致，四段，非候选）。 -/
def eventTally (xs : List (Seg P)) : Nat × Nat × Nat :=
  let es := legacyEvents xs
  ((es.filter fun e => eventClass xs e == .formal).length,
   (es.filter fun e => eventClass xs e == .fourSeg).length,
   (es.filter fun e => eventClass xs e == .nonCandidate).length)

/-! ## 五、基底形状布尔与对照判据 -/

/-- 方向严格交替。 -/
def altB (xs : List (Seg P)) : Bool :=
  (xs.zip xs.tail).all fun p => decide (p.1.dir ≠ p.2.dir)

/-- 每段 `priceDir? = some dir`（严格价向）。 -/
def strictPriceDirB (xs : List (Seg P)) : Bool :=
  xs.all fun s => decide (s.priceDir? = some s.dir)

/-- 真实端价相接 `exit = entry`（`Chan.Proofs.BaseInstanceBasics.HasJoinedEndpoints` 的布尔版）。 -/
def exitJoinedB (xs : List (Seg P)) : Bool :=
  (xs.zip xs.tail).all fun p => decide (p.1.exit = p.2.entry)

/-- 包络端点相接 `zigEnd = zigStart`（`Zigzag` 的布尔版；即
`ChanTest.BaseInstanceWitnesses.checkStrictJoinedZig` 的第三分量）。S2 深度 0 回归闸只认它。 -/
def zigzagB (xs : List (Seg P)) : Bool :=
  (xs.zip xs.tail).all fun p => decide (p.1.zigEnd = p.2.zigStart)

/-- 执行体须对每个基底输出全报的三分量：（严格价向，真实端价相接，包络端点相接）。 -/
def baseShapeFlags (xs : List (Seg P)) : Bool × Bool × Bool :=
  (strictPriceDirB xs, exitJoinedB xs, zigzagB xs)

/-- 去掉「首个位置」条款的对照判据：只留时序门与几何定位。 -/
def thirdAtNoFirst (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat) : Bool :=
  decide (z.start + 3 ≤ k) && z.thirdShapeAt d xs k

end Defs

/-- 指定方向、包络与真实首尾价的自然数段。 -/
def mkSegE (d : Dir) (lo hi en ex idx : Nat) (h : lo ≤ hi) (he : lo ≤ en ∧ en ≤ hi)
    (hx : lo ≤ ex ∧ ex ≤ hi) : Seg Nat :=
  Seg.ofBounds d ⟨lo, hi, h⟩ ⟨idx, idx + 1, Nat.le_succ idx⟩ en ex he hx

/-! ## 六、旧扫描器的对拍（#2296 裁定书 r2 第五节） -/

/-- 裁定书 V3-7（第 308 行）。 -/
def v37 : List (Seg Nat) := prices [0, 1, 0, 3, 2, 5, 4]

/-- 裁定书 V3-10（第 312 行），含相邻同向段。 -/
def v310 : List (Seg Nat) := prices [0, 1, 0, 2, 3, 4, 2]

/-- 裁定书 V4-2（第 321 行）的标准上涨折线。 -/
def v42 : List (Seg Nat) := prices [10, 6, 9, 7, 20, 16, 19, 17]

/-- V3-7：OLD 两档 `some (3, false)`，主线两档 `none`；旧命中归四段。 -/
theorem dd02_matches_ruling_V3_7 :
    firstBreakOrExpandAtDd02? v37 0 true = some (3, false) ∧
    firstBreakOrExpandAtDd02? v37 0 false = some (3, false) ∧
    firstBreakOrExpand? v37 0 true = none ∧
    firstBreakOrExpand? v37 0 false = none ∧
    legacyClassAt v37 0 = some .fourSeg ∧
    mainlineViolations v37 = 0 := by
  decide +kernel

/-- V3-10：OLD 两档 `some (4, false)`，主线两档 `none`；旧命中下标 4 大于 `stop = 3`，归非候选。 -/
theorem dd02_matches_ruling_V3_10 :
    firstBreakOrExpandAtDd02? v310 0 true = some (4, false) ∧
    firstBreakOrExpandAtDd02? v310 0 false = some (4, false) ∧
    firstBreakOrExpand? v310 0 true = none ∧
    firstBreakOrExpand? v310 0 false = none ∧
    (legacyScanHit? v310 0).map (fun h => (h.k, h.side, h.z.stop)) = some (4, .up, 3) ∧
    legacyTally v310 = (0, 0, 1) ∧
    mainlineViolations v310 = 0 := by
  decide +kernel

/-- V4-2：裁定书第 321 行 `expandsWith` 的 OLD 为真、NEW 为假；前枢 `[0,4)` 与后枢 `[4,7)` 上
冻结版读 `zone` 为真，主干读 `zZone` 为假。所以 OLD 扫描器两档标志位为真；主线标志位为假。 -/
theorem dd02_matches_ruling_V4_2 :
    ((Center.window? v42 0 4).bind fun z => (Center.window? v42 4 7).map fun w =>
      (expandsWithAtDd02 z w, expandsWith z w)) = some (true, false) ∧
    firstBreakOrExpandAtDd02? v42 0 true = some (4, true) ∧
    firstBreakOrExpandAtDd02? v42 0 false = some (4, true) ∧
    firstBreakOrExpand? v42 0 true = some (4, false) ∧
    firstBreakOrExpand? v42 0 false = some (4, false) ∧
    legacyClassAt v42 0 = some .formal ∧
    (legacyScanHit? v42 0).map (fun h => (h.cutEnd, h.hasExp)) = some (4, true) := by
  decide +kernel

/-- 否证保留：起草件 `WF1R60Stats.firstBreakOrExpandC?` 是 C 提交函数体配主干 `hasExpansionAfter`
（即 `firstBreakOrExpandDd02With? hasExpansionAfter`），在 V4-2 上两档标志位与冻结版不同。
「逐字重述 C 提交扫描器」不成立；T 档切点下标在该例相同。 -/
theorem draftCopy_ne_dd02_V4_2 :
    firstBreakOrExpandDd02With? (hasExpansionAfter (P := Nat)) v42 0 true = some (4, false) ∧
    firstBreakOrExpandAtDd02? v42 0 true = some (4, true) ∧
    firstBreakOrExpandDd02With? (hasExpansionAfter (P := Nat)) v42 0 false = some (4, false) ∧
    firstBreakOrExpandAtDd02? v42 0 false = some (4, true) := by
  decide +kernel

/-! ## 七、S2 深度 0 前提的见证：回归闸只认包络端点相接（`zigzagB`） -/

/-- 起草件 `altNJ`：交替，包络与真实端价都不相接。 -/
def altNJ : AltSeq Nat :=
  ⟨[mkSegE .up 0 1 0 1 0 (by decide) (by decide) (by decide),
    mkSegE .down 0 1 1 0 1 (by decide) (by decide) (by decide),
    mkSegE .up 0 1 0 1 2 (by decide) (by decide) (by decide),
    mkSegE .down 2 3 3 2 3 (by decide) (by decide) (by decide),
    mkSegE .up 0 5 0 5 4 (by decide) (by decide) (by decide),
    mkSegE .down 2 4 4 2 5 (by decide) (by decide) (by decide)],
   by decide +kernel⟩

/-- 复核工位 `WF1R60RevA.altExitJoined`：交替、真实端价逐段相接（下段 `[3,9]` 自 9 起收于 8），包络不相接。 -/
def altExitJoined : AltSeq Nat :=
  ⟨[mkSegE .up 1 6 1 6 0 (by decide) (by decide) (by decide),
    mkSegE .down 4 6 6 4 1 (by decide) (by decide) (by decide),
    mkSegE .up 4 9 4 9 2 (by decide) (by decide) (by decide),
    mkSegE .down 3 9 9 8 3 (by decide) (by decide) (by decide),
    mkSegE .up 8 12 8 12 4 (by decide) (by decide) (by decide),
    mkSegE .down 2 12 12 2 5 (by decide) (by decide) (by decide),
    mkSegE .up 2 3 2 3 6 (by decide) (by decide) (by decide)],
   by decide +kernel⟩

/-- 复核工位 `WF1R60RevIfaceB.joinedNotZig`：与 `segmentBase` 输出同形（严格价向、真实端价相接），不是 `Zigzag`。 -/
def joinedNotZig : AltSeq Nat :=
  ⟨[mkSegE .up 2 4 2 4 0 (by decide) (by decide) (by decide),
    mkSegE .down 0 4 4 0 1 (by decide) (by decide) (by decide),
    mkSegE .up 0 4 0 1 2 (by decide) (by decide) (by decide),
    mkSegE .down 0 1 1 0 3 (by decide) (by decide) (by decide),
    mkSegE .up 0 6 0 6 4 (by decide) (by decide) (by decide),
    mkSegE .down 5 6 6 5 5 (by decide) (by decide) (by decide)],
   by decide +kernel⟩

/-- 三条交替而 `zigzagB = false` 的深度 0 段列上都有非候选位置；主线该处 `thirdAt` 为假，
主线块尾扫描器两档不给切点，逐类主线检查无违例。其中后两条真实端价相接。 -/
theorem nonZigzag_nonCandidate_at_depth0 :
    baseShapeFlags altNJ.items = (true, false, false) ∧
    legacyTally altNJ.items = (0, 0, 1) ∧
    mainlineViolations altNJ.items = 0 ∧
    firstBreakOrExpand? altNJ.items 0 true = none ∧
    baseShapeFlags altExitJoined.items = (true, true, false) ∧
    (legacyScanHit? altExitJoined.items 0).map (fun h => (h.k, h.side, h.z.stop)) =
      some (5, .down, 4) ∧
    legacyClassAt altExitJoined.items 0 = some .nonCandidate ∧
    mainlineViolations altExitJoined.items = 0 ∧
    baseShapeFlags joinedNotZig.items = (true, true, false) ∧
    (legacyScanHit? joinedNotZig.items 0).map (fun h => (h.k, h.side, h.z.stop)) =
      some (4, .up, 3) ∧
    legacyClassAt joinedNotZig.items 0 = some .nonCandidate ∧
    mainlineViolations joinedNotZig.items = 0 ∧
    firstBreakOrExpand? joinedNotZig.items 0 true = none ∧
    firstBreakOrExpand? joinedNotZig.items 0 false = none := by
  decide +kernel

/-! ## 八、去重口径的见证 -/

/-- 复核工位 `WF1R60RevA.altDedupe`：上 [2,3]、下 [0,2]、上 [0,2]、下 [0,1]、上 [0,3]、下 [3,4]；交替，包络不相接。 -/
def altDedupe : AltSeq Nat :=
  ⟨[mkSegE .up 2 3 2 3 0 (by decide) (by decide) (by decide),
    mkSegE .down 0 2 2 0 1 (by decide) (by decide) (by decide),
    mkSegE .up 0 2 0 2 2 (by decide) (by decide) (by decide),
    mkSegE .down 0 1 1 0 3 (by decide) (by decide) (by decide),
    mkSegE .up 0 3 0 3 4 (by decide) (by decide) (by decide),
    mkSegE .down 3 4 4 3 5 (by decide) (by decide) (by decide)],
   by decide +kernel⟩

/-- 否证保留：「取最小种子」去重把主线接受的离开段 `(4, up)` 判成非候选。
种子 0、1、2 分别归非候选、一致、四段；主线在种子 1 的最大延伸枢上 `departureIndex? .up = some 4`。
事件级分类（存在种子归一致即一致）给一致。 -/
theorem dedupe_minSeed_disagrees :
    eventClasses altDedupe.items (4, .up) = [.nonCandidate, .formal, .fourSeg] ∧
    minSeedClass? altDedupe.items (4, .up) = some .nonCandidate ∧
    eventClass altDedupe.items (4, .up) = .formal ∧
    ((Center.window? altDedupe.items 1 (1 + extRun altDedupe.items 1)).bind fun z =>
      z.departureIndex? .up altDedupe.items) = some 4 ∧
    legacyTally altDedupe.items = (1, 1, 1) ∧
    eventTally altDedupe.items = (1, 0, 0) := by
  decide +kernel

/-- 反例工位 §17：共端交替的 `prices [0, 3, 2, 3, 0, 1]` 上，同一离开段 `(3, down)` 在种子 0 归一致、
种子 1 归四段。按种子计的四段计数 1 是主线从种子 0 接受的离开段，不是否决次数。 -/
def zz032301 : List (Seg Nat) := prices [0, 3, 2, 3, 0, 1]

theorem perSeed_fourSeg_counts_accepted :
    zigzagB zz032301 = true ∧
    eventClasses zz032301 (3, .down) = [.formal, .fourSeg] ∧
    legacyTally zz032301 = (1, 1, 0) ∧
    eventTally zz032301 = (1, 0, 0) := by
  decide +kernel

/-! ## 九、N 型命题（不涉规则，对一切线序 `P`）：均已内核验证；仍属未冻结候选 -/

section Pending

universe u v w
variable {P : Type _} [LinearOrder P]

/-- 主干 `Chan.Proofs.Fm10bExpandBranch` 同名私有引理的副本。 -/
private theorem findSome?_map_opt' {α : Type u} {β : Type v} {γ : Type w}
    (l : List α) (g : α → Option β) (f : β → γ) :
    l.findSome? (fun x => (g x).map f) = (l.findSome? g).map f := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.findSome?_cons]
    cases g a with
    | none => exact ih
    | some b => rfl

/-- 主干同名私有引理的副本。 -/
private theorem findSome?_eq_some_exists' {α : Type u} {β : Type v}
    {l : List α} {g : α → Option β} {b : β}
    (h : l.findSome? g = some b) : ∃ x ∈ l, g x = some b := by
  induction l with
  | nil => simp at h
  | cons a rest ih =>
    simp only [List.findSome?_cons] at h
    cases ha : g a with
    | none =>
      rw [ha] at h
      obtain ⟨x, hx, hgx⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem _ hx, hgx⟩
    | some v =>
      rw [ha] at h
      cases h
      exact ⟨a, List.mem_cons_self, ha⟩


/-- 已证：冻结扫描器 T 档与结构化命中同输出（桥接，证明路线同主干 `firstBreakOrExpandB_eq_scanHitB`）。 -/
theorem dd02_T_eq_legacyScanHit (xs : List (Seg P)) (seed : Nat) :
    firstBreakOrExpandAtDd02? xs seed true =
      (legacyScanHit? xs seed).map (fun h => (h.cutEnd, h.hasExp)) := by
  unfold firstBreakOrExpandAtDd02? firstBreakOrExpandDd02With? legacyScanHit?
  simp only [Bind.bind, Option.bind]
  cases Center.window? xs seed (seed + extRun xs seed) with
  | none => rfl
  | some z =>
    dsimp only
    cases xs[z.stop]? with
    | none => rfl
    | some next =>
      dsimp only
      by_cases hext : decide (z.extendsWith next) = true
      · simp only [hext, ↓reduceIte]; rfl
      · simp only [hext, Bool.false_eq_true, ↓reduceIte]
        rw [← findSome?_map_opt']
        congr 1
        funext k
        cases xs[k]? with
        | none => rfl
        | some leave =>
          dsimp only
          cases xs[k+1]? with
          | none => rfl
          | some back =>
            dsimp only
            cases back.dir.flip <;> dsimp only <;> split <;> simp_all

/-- 命中下标不早于 `z.stop - 1`。 -/
theorem legacyScanHit_k_ge {xs : List (Seg P)} {seed : Nat} {h : ScanHit P}
    (hh : legacyScanHit? xs seed = some h) : h.z.stop - 1 ≤ h.k := by
  unfold legacyScanHit? at hh
  simp only [Bind.bind, Option.bind] at hh
  cases hw : Center.window? xs seed (seed + extRun xs seed) with
  | none => simp [hw] at hh
  | some z =>
    rw [hw] at hh; dsimp only at hh
    cases hn : xs[z.stop]? with
    | none => simp [hn] at hh
    | some next =>
      rw [hn] at hh; dsimp only at hh
      by_cases hext : decide (z.extendsWith next) = true
      · simp only [hext, ↓reduceIte] at hh; cases hh
      · simp only [hext, Bool.false_eq_true, ↓reduceIte] at hh
        obtain ⟨k, hk_mem, hstep⟩ := findSome?_eq_some_exists' hh
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk_mem
        cases hl : xs[z.stop - 1 + i]? with
        | none => simp [hl] at hstep
        | some leave =>
          rw [hl] at hstep; dsimp only at hstep
          cases hb : xs[z.stop - 1 + i + 1]? with
          | none => simp [hb] at hstep
          | some back =>
            rw [hb] at hstep; dsimp only at hstep
            cases hside : back.dir.flip <;> rw [hside] at hstep <;> dsimp only at hstep
            · split at hstep
              · cases hstep; simp
              · cases hstep
            · split at hstep
              · cases hstep; simp
              · cases hstep

/-- 已证：`other` 类不可达，扫描自 `z.stop - 1 ≥ z.start + 2` 起。 -/
theorem legacyClass_ne_other (xs : List (Seg P)) (n : Nat) :
    legacyClassAt xs n ≠ some .other := by
  intro hc
  unfold legacyClassAt at hc
  cases hh : legacyScanHit? xs n with
  | none => rw [hh] at hc; cases hc
  | some h =>
    rw [hh] at hc
    have hcls : classifyHit h.z h.k = .other := Option.some.inj hc
    have hk := legacyScanHit_k_ge hh
    have hcov : h.z.start + 3 ≤ h.z.stop := by
      simp only [Center.stop, Center.cover, List.length_cons]; omega
    unfold classifyHit at hcls
    split_ifs at hcls
    omega

end Pending
end Chan.Audit.Separation.Fm60bLegacyTally

/-! ## 统计口径的证明：先核验两格几何，再接回原签名。 -/

section
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order Chan.Defs.Level
open Chan.Proofs.CenterBasics Chan.Proofs.Fm10bExpandBranch Chan.Proofs.InterfaceLaws
open Chan.Audit.Separation.Fm60bLegacyTally
namespace Chan.Audit.Separation.Fm60bLegacyTally.EventProof
variable {P : Type _} [LinearOrder P]
def step (xs:List (Seg P)) (z:Center P) (k:Nat) : Option (ScanHit P) := do
      let leave ← xs[k]?
      let back ← xs[k+1]?
      let side := back.dir.flip
      let (gap, third) := match side with
        | .up => (decide (z.leavesUp leave), decide (z.thirdBuyEvent leave back))
        | .down => (decide (z.leavesDown leave), decide (z.thirdSellEvent leave back))
      if third then
        some ⟨z, k, side, if gap then k else k + 1, hasExpansionAfterAtDd02 xs z k, .viaThird⟩
      else none
def near {P:Type _} [LinearOrder P] (z:Center P) (s:Seg P) : Dir→Prop
 | .up=>z.leavesUp s
 | .down=>z.leavesDown s
theorem shapeNear {xs:List (Seg P)} {z:Center P} {d:Dir} {i:Nat}
 (h:z.thirdShapeAt d xs i=true) : ∃ s,xs[z.stop]?=some s ∧ near z s d := by
 cases d with
 | up=>
   obtain ⟨_,l,b,hl,hb,(hh|⟨rfl,hg⟩),he⟩:=(thirdShapeAt_up_iff _ _ _).mp h
   · exact ⟨b,hh ▸ hb,he.2.2⟩
   · exact ⟨l,hl,hg⟩
 | down=>
   obtain ⟨_,l,b,hl,hb,(hh|⟨rfl,hg⟩),he⟩:=(thirdShapeAt_down_iff _ _ _).mp h
   · exact ⟨b,hh ▸ hb,he.2.2⟩
   · exact ⟨l,hl,hg⟩
theorem sameSide {xs:List (Seg P)} {z:Center P} {d e:Dir} {i j:Nat}
 (a:z.thirdShapeAt d xs i=true) (b:z.thirdShapeAt e xs j=true) : d=e := by
 obtain ⟨s,hs,hn⟩:=shapeNear a;obtain ⟨t,ht,hm⟩:=shapeNear b
 rw [hs] at ht;cases ht
 cases d <;> cases e <;> first | rfl | exact False.elim (leavesUp_not_leavesDown _ _ ⟨hn,hm⟩) | exact False.elim (leavesUp_not_leavesDown _ _ ⟨hm,hn⟩)
theorem sg (z:Center P) : z.start+3≤z.stop := by simp [Center.stop,Center.cover]
theorem stepId {xs:List (Seg P)} {z:Center P} {i:Nat} {h:ScanHit P}
 (he:step xs z i=some h) : h.z=z ∧ h.k=i := by
 unfold step at he
 cases hl:xs[i]? <;> simp [hl] at he
 rename_i l
 cases hb:xs[i+1]? <;> simp [hb] at he
 rename_i b
 cases hs:b.dir.flip <;> rw [hs] at he <;> dsimp only at he <;> rcases he with ⟨_,rfl⟩ <;> exact ⟨rfl,rfl⟩

/-- 扫描器前两格的命中侧与正式几何槽完全相同。第二格须用首个不延伸段的整段分离。 -/
theorem slot {xs:List (Seg P)} {z:Center P} {s:Seg P} {i:Nat}
 (cov:xs.extract z.start z.stop=z.cover) (hn:xs[z.stop]?=some s)
 (ne:¬z.extendsWith s) (pos:i+1=z.stop ∨ i=z.stop) (d:Dir) :
 (step xs z i).map (·.side)=some d ↔ z.thirdShapeAt d xs i=true := by
 have g:=z.core.ordered
 have sg0:=s.range.ordered
 have dis : s.range.hi<z.core.lo ∨ z.core.hi<s.range.lo := by
   rw [Center.extendsWith,Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi,not_and_or,not_le,not_le] at ne
   exact ne
 cases hl:xs[i]? with
 | none=>simp [step,thirdShapeAt,hl,cov]
 | some l=>
   cases hb:xs[i+1]? with
   | none=>simp [step,thirdShapeAt,hl,hb,cov]
   | some b=>
     have gapU : (z.core.hi<l.range.hi) → i+1=z.stop ∨ (i=z.stop ∧ z.leavesUp l) := by
       intro h;rcases pos with h|rfl
       · exact Or.inl h
       · rw [hl] at hn;cases hn
         rcases dis with hu|hu
         · exact False.elim ((not_lt_of_ge g) (lt_trans h hu))
         · exact Or.inr ⟨rfl,hu⟩
     have gapD : (l.range.lo<z.core.lo) → i+1=z.stop ∨ (i=z.stop ∧ z.leavesDown l) := by
       intro h;rcases pos with h|rfl
       · exact Or.inl h
       · rw [hl] at hn;cases hn
         rcases dis with hu|hu
         · exact Or.inr ⟨rfl,hu⟩
         · exact False.elim ((not_lt_of_ge g) (lt_trans hu h))
     cases bd:b.dir <;> cases d <;>
       simp [step,thirdShapeAt,hl,hb,cov,bd,Dir.flip,thirdBuyEvent,thirdSellEvent] <;>
       first | exact fun h _=>gapD h | exact fun h _=>gapU h
end Chan.Audit.Separation.Fm60bLegacyTally.EventProof
end

section
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order Chan.Defs.Level
open Chan.Proofs.CenterBasics Chan.Proofs.Fm10bExpandBranch
open Chan.Audit.Separation.Fm60bLegacyTally
namespace Chan.Audit.Separation.Fm60bLegacyTally.EventProof
variable {P : Type _} [LinearOrder P]
def triple (h:ScanHit P) := (h.k,h.side,classifyHit h.z h.k)
theorem classified (z:Center P) (i:Nat) : classifyHit z i=.formal ↔ z.start+3≤i ∧ i≤z.stop := by
 unfold classifyHit;split_ifs <;> simp_all
private theorem expandRange (a n:Nat) : (List.range (n+1)).map (a+·) =
 a::(List.range n).map (fun i=>a+1+i) := by
 rw [List.range_succ_eq_map,List.map_cons,List.map_map]
 simp only [Nat.add_zero,Function.comp_def,List.cons.injEq,true_and]
 congr 1;funext i;omega

theorem twoSlots {xs:List (Seg P)} {z:Center P} {s:Seg P}
 (cov:xs.extract z.start z.stop=z.cover) (hn:xs[z.stop]?=some s) (ne:¬z.extendsWith s) (k:Nat) (d:Dir) :
 (((List.range (xs.length-(z.stop-1))).map (z.stop-1+·)).findSome? (step xs z)).map triple=some (k,d,.formal)
 ↔ z.departureIndex? d xs=some k := by
 let a:=z.stop-1
 let b:=z.stop
 have sg0:=sg z
 have ab:a+1=b:=by dsimp [a,b];omega
 have bound:b<xs.length:=(List.getElem?_eq_some_iff.mp hn).1
 have hh:xs.length-a=(xs.length-a-2)+2:=by omega
 let tail:=(List.range (xs.length-a-2)).map (fun i=>b+1+i)
 have spl:(List.range (xs.length-a)).map (a+·)=a::b::tail:=by
   conv_lhs=>rw [hh,expandRange,ab,expandRange]
 have sa:∀ e,(step xs z a).map (·.side)=some e ↔ z.thirdShapeAt e xs a=true :=
   slot cov hn ne (Or.inl ab)
 have sb:∀ e,(step xs z b).map (·.side)=some e ↔ z.thirdShapeAt e xs b=true :=
   slot cov hn ne (Or.inr rfl)
 have noneTail : ¬ ((tail.findSome? (step xs z)).map triple=some (k,d,.formal)) := by
   intro ht;obtain ⟨h,hf,eq⟩:=Option.map_eq_some_iff.mp ht
   obtain ⟨i,hi,hs⟩:=List.exists_of_findSome?_eq_some hf
   obtain ⟨j,_,rfl⟩:=List.mem_map.mp hi
   have ix:=stepId hs
   have hc:classifyHit h.z h.k=.formal:=congrArg (fun p=>p.2.2) eq
   obtain ⟨_,hb⟩:= (classified _ _).mp hc
   rw [ix.1,ix.2] at hb;dsimp [b] at hb;omega
 have dep : z.departureIndex? d xs=some k ↔
     z.start+3≤k ∧ ((k=a ∧ z.thirdShapeAt d xs a=true) ∨
      (k=b ∧ z.thirdShapeAt d xs a=false ∧ z.thirdShapeAt d xs b=true)) := by
   rw [departureIndex?_eq_some_iff,thirdAt_iff]
   constructor
   · rintro ⟨hle,sh,h|⟨h,prev⟩⟩
     · have ka:k=a:=by dsimp [a];omega
       exact ⟨hle,Or.inl ⟨ka,ka ▸ sh⟩⟩
     · exact ⟨hle,Or.inr ⟨h,prev,by simpa [b,←h] using sh⟩⟩
   · rintro ⟨hle,⟨rfl,hp⟩|⟨rfl,prev,hp⟩⟩
     · exact ⟨hle,hp,Or.inl ab⟩
     · exact ⟨hle,hp,Or.inr ⟨rfl,prev⟩⟩
 change ((List.findSome? _ ((List.range (xs.length-a)).map (a+·))).map triple)=_ ↔ _
 rw [spl,dep,List.findSome?_cons]
 cases ha:step xs z a with
 | some u=>
   have ha':z.thirdShapeAt u.side xs a=true := (sa _).mp (by rw [ha];rfl)
   have ca:=stepId ha
   have sd:z.thirdShapeAt d xs a=true ↔ u.side=d := by rw [←sa,ha];simp
   change some (triple u)=some _ ↔ _
   simp only [Option.some.injEq,triple,Prod.mk.injEq,ca,classified]
   constructor
   · rintro ⟨rfl,he,ge,_⟩;exact ⟨ge,Or.inl ⟨rfl,sd.mpr he⟩⟩
   · rintro ⟨ge,⟨rfl,h⟩|⟨rfl,prev,h⟩⟩
     · exact ⟨rfl,sd.mp h,ge,by dsimp [a];omega⟩
     · have e:=sameSide ha' h
       rw [sd.mpr e] at prev;contradiction
 | none=>
   have na:z.thirdShapeAt d xs a=false := by
     cases he:z.thirdShapeAt d xs a with
     | false=>rfl
     | true=>have bad:=(sa d).mpr he;rw [ha] at bad;contradiction
   change (List.findSome? _ (b::tail)).map triple=_ ↔ _
   rw [List.findSome?_cons]
   cases hb:step xs z b with
   | some v=>
     have cb:=stepId hb
     have sd:z.thirdShapeAt d xs b=true ↔ v.side=d := by rw [←sb,hb];simp
     change some (triple v)=some _ ↔ _
     simp only [Option.some.injEq,triple,Prod.mk.injEq,cb,classified,na,Bool.false_eq_true, and_false,false_or,true_and,sd]
     dsimp [b] at *;constructor
     · rintro ⟨rfl,e,_⟩;exact ⟨sg0,rfl,e⟩
     · rintro ⟨_,rfl,e⟩;exact ⟨rfl,e,sg0,le_rfl⟩
   | none=>
     have nb:z.thirdShapeAt d xs b=false := by
       cases he:z.thirdShapeAt d xs b with
       | false=>rfl
       | true=>have bad:=(sb d).mpr he;rw [hb] at bad;contradiction
     simpa only [na,nb,Bool.false_eq_true,and_false,or_false,iff_false] using noneTail
private theorem window_start_stop {xs : List (Seg P)} {i j : Nat} {z : Center P}
    (hw : Center.window? xs i j = some z) :
    z.start = i ∧ z.stop = j ∧ j ≤ xs.length ∧ xs.extract z.start z.stop = z.cover := by
  unfold Center.window? at hw
  split at hw
  · simp at hw
  · rename_i hle
    have hj : j ≤ xs.length := Nat.not_lt.mp hle
    cases he : xs.extract i j with
    | nil => simp [he] at hw
    | cons a r1 =>
      cases r1 with
      | nil => simp [he] at hw
      | cons b r2 =>
        cases r2 with
        | nil => simp [he] at hw
        | cons c tail =>
          rw [he] at hw; dsimp only at hw
          split at hw
          · rename_i hseed
            split at hw
            · rename_i hext
              cases hw
              have hlen : (a :: b :: c :: tail).length = j - i := by
                have hex : (xs.extract i j).length = min j xs.length - i := by
                  simp [List.extract]; omega
                rw [← he, hex, Nat.min_eq_left hj]
              have hst : (Center.mk i a b c tail hseed hext).stop = j := by
                simp only [Center.stop, Center.cover, List.length_cons] at hlen ⊢
                omega
              exact ⟨rfl, hst, hj, by simpa [hst, Center.cover] using he⟩
            · simp at hw
          · simp at hw

theorem legacy_formal_iff_departure (xs : List (Seg P)) (n k : Nat) (d : Dir) :
    ((legacyScanHit? xs n).map fun h => (h.k,h.side,classifyHit h.z h.k))=some (k,d,.formal) ↔
      ((Center.window? xs n (n+extRun xs n)).bind fun z => z.departureIndex? d xs)=some k := by
 unfold legacyScanHit?
 change ((do
    let z ← Center.window? xs n (n+extRun xs n)
    let s ← xs[z.stop]?
    if decide (z.extendsWith s) then none else
       ((List.range (xs.length-(z.stop-1))).map (z.stop-1+·)).findSome? (step xs z)).map triple)=_ ↔ _
 cases hw:Center.window? xs n (n+extRun xs n) with
 | none=>simp
 | some z=>
   have cov:xs.extract z.start z.stop=z.cover:=(window_start_stop hw).2.2.2
   simp only [Bind.bind,Option.bind]
   cases hn:xs[z.stop]? with
   | none=>
     simp only [Option.map_none,reduceCtorEq,false_iff]
     intro h;obtain ⟨s,hs,_⟩:=shapeNear (thirdAt_imp_thirdShapeAt ((departureIndex?_eq_some_iff _ _ _ _).mp h))
     rw [hn] at hs;contradiction
   | some s=>
     by_cases he:z.extendsWith s
     · simp [he];intro h
       obtain ⟨t,ht,ht'⟩:=shapeNear (thirdAt_imp_thirdShapeAt ((departureIndex?_eq_some_iff _ _ _ _).mp h))
       rw [hn] at ht;cases ht
       have lo:=(Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp he
       cases d with
       | up=>exact (not_lt_of_ge lo.2) ht'
       | down=>exact (not_lt_of_ge lo.1) ht'
     · simpa [he] using twoSlots cov hn he k d
end Chan.Audit.Separation.Fm60bLegacyTally.EventProof
end

section
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order Chan.Defs.Level
open Chan.Proofs.Fm10bExpandBranch
open Chan.Audit.Separation.Fm60bLegacyTally
namespace Chan.Audit.Separation.Fm60bLegacyTally.EventProof
variable {P : Type _} [LinearOrder P]
private theorem inFold {α:Type _} [BEq α] [LawfulBEq α] (l acc:List α) (q:α) :
 q∈l.foldl (fun a e=>if a.contains e then a else a++[e]) acc ↔ q∈acc ∨ q∈l := by
 induction l generalizing acc with
 | nil=>simp
 | cons e l ih=>
   simp only [List.foldl_cons,List.mem_cons,ih]
   by_cases he:e∈acc
   · simp [he];aesop
   · simp [he,or_assoc]
theorem eventsMem (xs:List (Seg P)) (k:Nat) (d:Dir) :
 (k,d)∈legacyEvents xs ↔ ∃ n<xs.length,∃ h, legacyScanHit? xs n=some h ∧ h.k=k ∧ h.side=d := by
 unfold legacyEvents
 rw [inFold]
 simp only [List.not_mem_nil,false_or,List.mem_filterMap,List.mem_range,Option.map_eq_some_iff,Prod.mk.injEq]
theorem formalMem (xs:List (Seg P)) (k:Nat) (d:Dir) :
 eventClass xs (k,d)=.formal ↔
 ∃ n<xs.length,((legacyScanHit? xs n).map triple)=some (k,d,.formal) := by
 have cls : eventClass xs (k,d)=.formal ↔ .formal∈eventClasses xs (k,d) := by
   unfold eventClass
   dsimp only
   split_ifs <;> simp_all
 rw [cls,eventClasses,List.mem_filterMap]
 simp only [List.mem_range]
 constructor
 · rintro ⟨n,hn,h⟩;refine ⟨n,hn,?_⟩
   cases hh:legacyScanHit? xs n with
   | none=>simp [hh] at h
   | some u=>
     simp only [hh,Option.bind_some] at h
     split at h <;> simp_all [triple]
 · rintro ⟨n,hn,h⟩
   obtain ⟨u,hu,eq⟩:=Option.map_eq_some_iff.mp h
   simp only [triple,Prod.mk.injEq] at eq
   obtain ⟨rfl,rfl,cl⟩:=eq
   exact ⟨n,hn,by simp [hu,cl]⟩

/-- 旧 T 档按 (实际离开段,方向) 去重且至少有一个一致种子，恰是主线曾正式接受的事件。 -/
theorem eventClass_formal_iff (xs : List (Seg P)) (k : Nat) (d : Dir) :
    ((k,d)∈legacyEvents xs ∧ eventClass xs (k,d)=.formal) ↔
    ∃ n<xs.length,((Center.window? xs n (n+extRun xs n)).bind fun z=>z.departureIndex? d xs)=some k := by
 constructor
 · rintro ⟨_,hc⟩
   obtain ⟨n,hn,h⟩:=(formalMem xs k d).mp hc
   exact ⟨n,hn,(legacy_formal_iff_departure xs n k d).mp h⟩
 · rintro ⟨n,hn,dep⟩
   have h:=(legacy_formal_iff_departure xs n k d).mpr dep
   refine ⟨(eventsMem xs k d).mpr ?_,(formalMem xs k d).mpr ⟨n,hn,h⟩⟩
   obtain ⟨u,hu,eq⟩:=Option.map_eq_some_iff.mp h
   simp only [Prod.mk.injEq] at eq
   exact ⟨n,hn,u,hu,eq.1,eq.2.1⟩

end Chan.Audit.Separation.Fm60bLegacyTally.EventProof
end

section
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order Chan.Defs.Level
open Chan.Proofs.CenterBasics Chan.Proofs.Fm10bExpandBranch
open Chan.Audit.Separation.Fm60bLegacyTally Chan.Audit.Separation.Fm60bLegacyTally.EventProof
namespace Chan.Audit.Separation.Fm60bLegacyTally.TallyProof
variable {P : Type _} [LinearOrder P]
theorem fields {xs:List (Seg P)} {n j:Nat} {z:Center P} (hw:window? xs n j=some z) :
 z.start=n ∧ z.stop=j ∧ xs.extract z.start z.stop=z.cover := by
 obtain ⟨hs,hc⟩:=window?_cover hw
 obtain ⟨lo,hi⟩:=Chan.Proofs.InterfaceLaws.window?_le_len hw
 have h:(xs.extract n j).length=j-n:=by simp [List.extract];omega
 have he:z.stop=j:=by unfold Center.stop;rw [hs,hc,h];omega
 exact ⟨hs,he,by rw [hs,he,hc]⟩
theorem fullscan (xs:List (Seg P)) (n:Nat) :
 legacyScanHit? xs n=(do
   let z ← Center.window? xs n (n+extRun xs n)
   let s ← xs[z.stop]?
   if decide (z.extendsWith s) then none else
     ((List.range (xs.length-(z.stop-1))).map (z.stop-1+·)).findSome? (step xs z)) := rfl
theorem hitInfo {xs:List (Seg P)} {n:Nat} {h:ScanHit P} (hh:legacyScanHit? xs n=some h) :
 window? xs n (n+extRun xs n)=some h.z ∧
 (∃ s,xs[h.z.stop]?=some s ∧ ¬h.z.extendsWith s) ∧ step xs h.z h.k=some h := by
 rw [fullscan] at hh
 cases hw:window? xs n (n+extRun xs n) with
 | none=>simp [hw] at hh
 | some z=>
   cases he:xs[z.stop]? with
   | none=>simp [hw,he] at hh
   | some s=>
     by_cases ne:z.extendsWith s
     · simp only [hw,Option.bind_eq_bind,Option.bind_some,he,decide_eq_true ne,ite_true, reduceCtorEq] at hh
     · simp only [hw,Option.bind_eq_bind,Option.bind_some,he,decide_eq_false ne,Bool.false_eq_true,ite_false] at hh
       obtain ⟨i,_,hs⟩:=List.exists_of_findSome?_eq_some hh
       obtain ⟨hz,hk⟩:=stepId hs
       exact ⟨by rw [hz],⟨s,by simpa [hz] using he,by simpa [hz] using ne⟩,by simpa [hz,hk] using hs⟩
theorem firstHit {xs:List (Seg P)} {n:Nat} {z:Center P} {s:Seg P} {h:ScanHit P}
 (hw:window? xs n (n+extRun xs n)=some z) (hn:xs[z.stop]?=some s)
 (ne:¬z.extendsWith s) (hs:step xs z (z.stop-1)=some h) : legacyScanHit? xs n=some h := by
 rw [fullscan];simp only [hw,Option.bind_eq_bind,Option.bind_some,hn,ne,decide_false,Bool.false_eq_true,ite_false]
 have lt: z.stop-1<xs.length := by have:=(List.getElem?_eq_some_iff.mp hn).1;omega
 obtain ⟨m,e⟩:∃ m,xs.length-(z.stop-1)=m+1 := ⟨xs.length-(z.stop-1)-1,by omega⟩
 rw [e,List.range_succ_eq_map,List.map_cons,List.findSome?_cons,Nat.add_zero,hs]
theorem noOverlap {z:Center P} {s:Seg P} {d:Dir} (h:near z s d) : ¬z.extendsWith s := by
 intro ov;have q:=(Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp ov
 cases d with | up=>exact (not_lt_of_ge q.2) h | down=>exact (not_lt_of_ge q.1) h
theorem clsFour (z:Center P) (i:Nat) : classifyHit z i=.fourSeg ↔ i=z.start+2 := by
 unfold classifyHit;split_ifs <;> simp_all
theorem fourSeg_iff_shape (xs:List (Seg P)) (n:Nat) :
 legacyClassAt xs n=some .fourSeg ↔ extRun xs n=3 ∧ ∃ d:Dir,
  ((window? xs n (n+3)).bind fun z=>z.firstShapeIndex? d xs)=some (n+2) := by
 constructor
 · intro hc
   obtain ⟨h,hh,cl⟩:=Option.map_eq_some_iff.mp hc
   obtain ⟨hw,⟨s,hn,ne⟩,st⟩:=hitInfo hh
   have f:=fields hw;have ge:=sg h.z;have lb:=legacyScanHit_k_ge hh
   have eq: h.k=h.z.start+2 := (clsFour _ _).mp cl
   have er:extRun xs n=3:=by omega
   have ka:h.k=h.z.stop-1:=by omega
   have shape:h.z.thirdShapeAt h.side xs h.k=true:=(slot f.2.2 hn ne (Or.inl (by omega)) _).mp (by rw [st];rfl)
   refine ⟨er,h.side,?_⟩
   rw [er] at hw;rw [hw,Option.bind_some]
   unfold Center.firstShapeIndex?; rw [←ka,List.find?_cons_of_pos shape,eq,f.1]
 · rintro ⟨er,d,hi⟩
   cases hw:window? xs n (n+3) with
   | none=>simp [hw] at hi
   | some z=>
     rw [hw,Option.bind_some] at hi
     have f:=fields hw
     have eq:z.stop-1=n+2:=by omega
     have sh:z.thirdShapeAt d xs (z.stop-1)=true:=eq ▸ List.find?_some hi
     obtain ⟨s,hn,ns⟩:=shapeNear sh
     have ne:=noOverlap ns
     obtain ⟨h,hs,_⟩:=Option.map_eq_some_iff.mp ((slot f.2.2 hn ne (Or.inl (by omega)) d).mpr sh)
     have hh:=firstHit (n:=n) (by simpa [er] using hw) hn ne hs
     have ix:=stepId hs
     exact Option.map_eq_some_iff.mpr ⟨h,hh,(clsFour _ _).mpr (by rw [ix.1,ix.2,f.1,eq])⟩
end Chan.Audit.Separation.Fm60bLegacyTally.TallyProof
end

section
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order Chan.Defs.Level
open Chan.Proofs.CenterBasics Chan.Proofs.Fm10bExpandBranch
open Chan.Audit.Separation.Fm60bLegacyTally Chan.Audit.Separation.Fm60bLegacyTally.EventProof
namespace Chan.Audit.Separation.Fm60bLegacyTally.TallyProof
variable {P : Type _} [LinearOrder P]
theorem mainlineAgrees_of_hit (xs : List (Seg P)) (n : Nat) (h : ScanHit P)
 (hh : legacyScanHit? xs n = some h) : mainlineAgrees xs n h = true := by
 obtain ⟨hw,⟨s,hn,ne⟩,_⟩:=hitInfo hh
 have id (i:Nat) (d:Dir) : h.z.departureIndex? d xs=some i ↔
      (h.k,h.side,classifyHit h.z h.k)=(i,d,.formal) := by
   simpa only [hh,hw,Option.map_some,Option.bind_some,Option.some.injEq] using
     (Chan.Audit.Separation.Fm60bLegacyTally.EventProof.legacy_formal_iff_departure xs n i d).symm
 have neg (nc:classifyHit h.z h.k≠.formal) (d:Dir) : h.z.departureIndex? d xs=none := by
   cases he:h.z.departureIndex? d xs with
   | none=>rfl
   | some i=>exact False.elim (nc (congrArg (fun x=>x.2.2) ((id i d).mp he)))
 have noThird (nc:classifyHit h.z h.k≠.formal) (d:Dir) (i:Nat) : h.z.thirdAt d xs i=false := by
   cases ht:h.z.thirdAt d xs i with
   | false=>rfl
   | true=>have e:=(departureIndex?_eq_some_iff _ _ _ _).mpr ht;rw [neg nc] at e;contradiction
 unfold mainlineAgrees
 cases cl:classifyHit h.z h.k with
 | formal=>
   have dep:=(id h.k h.side).mpr (by rw [cl])
   simp [dep,(departureIndex?_eq_some_iff _ _ _ _).mp dep]
 | other=>
   exact False.elim (legacyClass_ne_other xs n (by simp [legacyClassAt,hh,cl]))
 | fourSeg=>
   have nc:classifyHit h.z h.k≠.formal:= by simp [cl]
   simp [noThird nc,neg nc]
 | nonCandidate=>
   have nc:classifyHit h.z h.k≠.formal:= by simp [cl]
   have allnone (i:Nat) : scanStep gateB xs h.z true i=none := by
     unfold scanStep
     cases hl:xs[i]? <;> simp
     rename_i l
     cases hb:xs[i+1]? <;> simp
     rename_i b
     cases bd:b.dir.flip <;> simp [noThird nc]
   have empty:scanHitB? xs n true=none := by
     unfold scanHitB? scanHitWith?
     simp only [hw,Option.bind_eq_bind,Option.bind_some,hn,decide_eq_false ne,Bool.false_eq_true,ite_false]
     apply List.findSome?_eq_none_iff.mpr
     exact fun i _=>allnone i
   simp [noThird nc,empty]
theorem mainlineViolations_eq_zero (xs : List (Seg P)) : mainlineViolations xs=0 := by
 unfold mainlineViolations
 rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
 intro n _
 cases hh:legacyScanHit? xs n with
 | none=>simp
 | some h=>simp [mainlineAgrees_of_hit _ _ _ hh]
end Chan.Audit.Separation.Fm60bLegacyTally.TallyProof
end

section
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order Chan.Defs.Level
open Chan.Proofs.CenterBasics Chan.Proofs.Fm10bExpandBranch
open Chan.Audit.Separation.Fm60bLegacyTally Chan.Audit.Separation.Fm60bLegacyTally.EventProof
namespace Chan.Audit.Separation.Fm60bLegacyTally.TallyProof
variable {P : Type _} [LinearOrder P]
private theorem takePass {α:Type _} (p:α→Bool) (l:List α) : ∀ s∈l.takeWhile p,p s=true := by
 induction l with
 | nil=>simp
 | cons a t ih=>cases h:p a <;> simp_all
private theorem nextFail {α:Type _} (p:α→Bool) (l:List α) {s:α}
 (h:l[(l.takeWhile p).length]?=some s) : p s=false := by
 induction l with
 | nil=>simp at h
 | cons a t ih=>
   cases ha:p a with
   | false=>simp [ha] at h;cases h;exact ha
   | true=>simp [ha] at h;exact ih h
/-- extRun 非零成核的最大窗实际存在；若窗后尚有段，恰是第一条脱核的段。 -/
theorem maxWindow {xs:List (Seg P)} {n:Nat} (hr:3≤extRun xs n) :
 ∃ z,window? xs n (n+extRun xs n)=some z ∧ ∀ s,xs[z.stop]?=some s→¬ z.extendsWith s := by
 cases hd:xs.drop n with
 | nil=>simp [extRun,hd] at hr
 | cons a t=>cases t with
   | nil=>simp [extRun,hd] at hr
   | cons b t=>cases t with
     | nil=>simp [extRun,hd] at hr
     | cons c t=>
       by_cases good:(seedBounds a b c).1≤(seedBounds a b c).2
       · let bar:Bar P:=⟨_,_,good⟩
         let p:=fun s:Seg P=>decide (overlaps bar s.range)
         let w:=t.takeWhile p
         have er:extRun xs n=3+w.length:=by simp [extRun,hd,good,w,p,bar]
         have hp:=List.takeWhile_prefix (l:=t) p
         have len: n+extRun xs n≤xs.length := by
           have l1:=congrArg List.length hd
           have l2:=hp.length_le;change w.length≤t.length at l2
           simp only [List.length_drop,List.length_cons] at l1;omega
         have ex:xs.extract n (n+extRun xs n)=a::b::c::w := by
           simp only [List.extract,Nat.add_sub_cancel_left,hd,er]
           rw [Nat.add_comm 3];change a::b::c::(t.take w.length)=_
           obtain ⟨r,hr⟩:=hp;change w++r=t at hr
           rw [←hr,List.take_left]
         have allO:∀ s∈w,overlaps bar s.range := fun s hs=>of_decide_eq_true (takePass p t s hs)
         let z:Center P:=⟨n,a,b,c,w,good,allO⟩
         have win:window? xs n (n+extRun xs n)=some z:=by
           unfold window?;rw [ite_eq_right (not_lt.mpr len),ex];simp only [good,↓reduceDIte]
           change (if e : ∀ s ∈ w, overlaps bar s.range then _ else _) = _
           rw [dite_eq_left allO]
         refine ⟨z,win,?_⟩
         intro s hs
         have endEq:= (fields win).2.1
         have hx:(xs.drop n)[3+w.length]?=some s:=by rw [List.getElem?_drop,←er,←endEq];exact hs
         rw [hd,Nat.add_comm 3] at hx
         change t[w.length]?=some s at hx
         have bad:=nextFail p t hx
         exact of_decide_eq_false bad
       · simp [extRun,hd,good] at hr
end Chan.Audit.Separation.Fm60bLegacyTally.TallyProof
end

section
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order Chan.Defs.Level
open Chan.Proofs.CenterBasics Chan.Proofs.Fm10bExpandBranch Chan.Proofs.AltBasics
open Chan.Audit.Separation.Fm60bLegacyTally Chan.Audit.Separation.Fm60bLegacyTally.EventProof
namespace Chan.Audit.Separation.Fm60bLegacyTally.TallyProof
variable {P : Type _} [LinearOrder P]
private theorem seam (zz:Zigzag P) : Joined zz.val.items := by
 intro n a b ha hb
 obtain ⟨hn,ha'⟩:=List.getElem?_eq_some_iff.mp ha
 obtain ⟨hn1,hb'⟩:=List.getElem?_eq_some_iff.mp hb
 have lt:n<(zz.val.items.zip zz.val.items.tail).length:=by simp [List.length_zip];omega
 have he:(zz.val.items.zip zz.val.items.tail)[n]'lt=(a,b):=by
   simp only [List.getElem_zip,List.getElem_tail,ha',hb']
 exact zz.property (a,b) (he ▸ List.getElem_mem lt)
private theorem prevTouch {xs:List (Seg P)} {z:Center P} {s:Seg P}
 (cov:xs.extract z.start z.stop=z.cover) (h:xs[z.stop-1]?=some s) : overlaps z.core s.range := by
 apply cover_overlaps_core;rw [←cov]
 apply List.mem_of_getElem? (i:=z.cover.length-1)
 have endEq:z.stop=z.start+z.cover.length:=rfl
 have hl:3≤z.cover.length:=by simp [Center.cover]
 have idx:z.start+(z.cover.length-1)=z.stop-1:=by omega
 simp only [List.extract,List.getElem?_take,List.getElem?_drop]
 rw [ite_eq_left (by omega),idx];exact h
theorem zigSlot (zz:Zigzag P) {z:Center P} {s:Seg P}
 (cov:zz.val.items.extract z.start z.stop=z.cover) (hn:zz.val.items[z.stop]?=some s)
 (ne:¬ z.extendsWith s) : z.thirdShapeAt s.dir.flip zz.val.items (z.stop-1)=true := by
 have hsg:=sg z
 have su:z.stop-1+1=z.stop:=by omega
 have ix: z.stop-1<zz.val.items.length:=by have:=(List.getElem?_eq_some_iff.mp hn).1;omega
 let l:=zz.val.items[z.stop-1]'ix
 have hl:zz.val.items[z.stop-1]?=some l:=List.getElem?_eq_getElem ix
 have hb:zz.val.items[z.stop-1+1]?=some s:=su ▸ hn
 have alt:=altSeq_adjacent_dir zz.val hl hb
 have join: l.zigEnd=s.zigStart:=seam zz hl hb
 have lo:=(Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp (prevTouch cov hl)
 have dis:s.range.hi<z.core.lo ∨ z.core.hi<s.range.lo := by
   rw [Center.extendsWith,Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi,not_and_or,not_le,not_le] at ne
   exact ne
 obtain ⟨buy,sell⟩:=zigzag_thirdEvent_iff zz z hl hb
 cases ds:s.dir with
 | up=>
   have dl:l.dir=.down:=by cases e:l.dir <;> simp_all [Dir.flip]
   have eq:l.range.lo=s.range.lo:=by simpa [Seg.zigEnd,Seg.zigStart,ds,dl] using join
   have gap:s.range.hi<z.core.lo:=dis.elim id (fun x=>False.elim ((not_lt_of_ge (eq ▸ lo.2)) x))
   exact (thirdShapeAt_down_iff _ _ _).mpr ⟨cov,l,s,hl,hb,Or.inl su,
     sell.mpr ⟨ds,by simpa [Seg.zigEnd,ds] using gap⟩⟩
 | down=>
   have dl:l.dir=.up:=by cases e:l.dir <;> simp_all [Dir.flip]
   have eq:l.range.hi=s.range.hi:=by simpa [Seg.zigEnd,Seg.zigStart,ds,dl] using join
   have gap:z.core.hi<s.range.lo:=dis.elim (fun x=>False.elim ((not_lt_of_ge (eq ▸ lo.1)) x)) id
   exact (thirdShapeAt_up_iff _ _ _).mpr ⟨cov,l,s,hl,hb,Or.inl su,
     buy.mpr ⟨ds,by simpa [Seg.zigEnd,ds] using gap⟩⟩
theorem zigzag_legacyHit_eq (zz:Zigzag P) (n:Nat) :
 (legacyScanHit? zz.val.items n).map (fun h=>(h.z,h.k,h.side))=
 (window? zz.val.items n (n+extRun zz.val.items n)).bind fun z=>
 zz.val.items[z.stop]?.map fun s=>(z,z.stop-1,s.dir.flip) := by
 cases hw:window? zz.val.items n (n+extRun zz.val.items n) with
 | none=>simp [fullscan,hw]
 | some z=>
   cases hn:zz.val.items[z.stop]? with
   | none=>simp [fullscan,hw,hn]
   | some s=>
     have f:=fields hw;have sg0:=sg z
     obtain ⟨w,hw',sep⟩:=maxWindow (xs:=zz.val.items) (n:=n) (by omega)
     rw [hw] at hw';cases hw'
     have ne:=sep s hn
     have sh:=zigSlot zz f.2.2 hn ne
     obtain ⟨h,stepH,hd⟩:=Option.map_eq_some_iff.mp ((slot f.2.2 hn ne (Or.inl (by omega)) _).mpr sh)
     have hh:=firstHit hw hn ne stepH
     have ident:=stepId stepH
     simp [hh,hn,ident,hd]
end Chan.Audit.Separation.Fm60bLegacyTally.TallyProof
end

section
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order Chan.Defs.Level
open Chan.Proofs.CenterBasics Chan.Proofs.Fm10bExpandBranch
open Chan.Audit.Separation.Fm60bLegacyTally Chan.Audit.Separation.Fm60bLegacyTally.EventProof
namespace Chan.Audit.Separation.Fm60bLegacyTally.TallyProof
variable {P : Type _} [LinearOrder P]
/-- 每个种子不出数、出四段或出一致的完全划分。 -/
theorem perSeed (zz:Zigzag P) (n:Nat) : legacyClassAt zz.val.items n=
 if 3≤extRun zz.val.items n ∧ n+extRun zz.val.items n<zz.val.items.length then
  some (if extRun zz.val.items n=3 then .fourSeg else .formal) else none := by
 let xs:=zz.val.items
 change legacyClassAt xs n=if 3≤extRun xs n ∧ n+extRun xs n<xs.length then _ else _
 by_cases ok:3≤extRun xs n ∧ n+extRun xs n<xs.length
 · rw [ite_eq_left ok]
   obtain ⟨z,hw,_⟩:=maxWindow ok.1
   have f:=fields hw
   have lim:z.stop<xs.length:=by omega
   let s:=xs[z.stop]'lim
   have hn:xs[z.stop]?=some s:=List.getElem?_eq_getElem lim
   have r: (legacyScanHit? xs n).map (fun h=>(h.z,h.k,h.side))=some (z,z.stop-1,s.dir.flip):=by
     have raw:=zigzag_legacyHit_eq zz n
     change (legacyScanHit? xs n).map _=(window? xs n (n+extRun xs n)).bind (fun z=>xs[z.stop]?.map _) at raw
     simpa only [hw,Option.bind_some,hn,Option.map_some] using raw
   obtain ⟨h,hh,eq⟩:=Option.map_eq_some_iff.mp r
   have hz:h.z=z:=congrArg Prod.fst eq
   have hk:h.k=z.stop-1:=congrArg (fun p=>p.2.1) eq
   unfold legacyClassAt;rw [hh,Option.map_some,hz,hk]
   change some (classifyHit z (z.stop-1))=some (if extRun xs n=3 then .fourSeg else .formal)

   split_ifs with e
   · apply congrArg some;apply (clsFour _ _).mpr;omega
   · apply congrArg some;apply (classified _ _).mpr;omega
 · rw [ite_eq_right ok]
   unfold legacyClassAt
   cases hh:legacyScanHit? xs n with
   | none=>rfl
   | some h=>
     obtain ⟨hw,⟨s,hn,_⟩,_⟩:=hitInfo hh
     have f:=fields hw;have ge:=sg h.z;have lt:=(List.getElem?_eq_some_iff.mp hn).1
     exact False.elim (ok ⟨by omega,by omega⟩)
theorem zigzag_no_nonCandidate (zz:Zigzag P) (n:Nat) :
 legacyClassAt zz.val.items n≠some .nonCandidate := by rw [perSeed];split_ifs <;> decide
theorem zigzag_tally_eq_extRun (zz:Zigzag P) :
 legacyTally zz.val.items =
 (((List.range zz.val.items.length).filter fun n=>
     decide (4≤extRun zz.val.items n ∧ n+extRun zz.val.items n<zz.val.items.length)).length,
  ((List.range zz.val.items.length).filter fun n=>
     decide (extRun zz.val.items n=3 ∧ n+3<zz.val.items.length)).length,0) := by
 unfold legacyTally classCount
 have e1 (n:Nat) : (legacyClassAt zz.val.items n==some .formal)=
    decide (4≤extRun zz.val.items n ∧ n+extRun zz.val.items n<zz.val.items.length) := by
   rw [perSeed];split_ifs <;> simp_all <;> omega
 have e2 (n:Nat) : (legacyClassAt zz.val.items n==some .fourSeg)=
    decide (extRun zz.val.items n=3 ∧ n+3<zz.val.items.length) := by
   rw [perSeed];split_ifs <;> simp_all; omega
 have e3 (n:Nat) : (legacyClassAt zz.val.items n==some .nonCandidate)=false :=
    beq_eq_false_iff_ne.mpr (zigzag_no_nonCandidate zz n)
 simp [e1,e2,e3]
end Chan.Audit.Separation.Fm60bLegacyTally.TallyProof
end

namespace Chan.Audit.Separation.Fm60bLegacyTally
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.Fm10bExpandBranch
section Pending
variable {P : Type _} [LinearOrder P]

/-- 主定理（双向）：种子 `n` 的旧命中归一致类且在 `(k, d)`，当且仅当同一最大延伸枢 `departureIndex? d = some k`。
对任意段列成立，不要求交替、共端或非零长。有界证据：`cex_enum.py` C1、C2。 -/
theorem legacy_formal_iff_departure (xs : List (Seg P)) (n k : Nat) (d : Dir) :
    ((legacyScanHit? xs n).map fun h => (h.k, h.side, classifyHit h.z h.k)) =
        some (k, d, .formal) ↔
      ((Center.window? xs n (n + extRun xs n)).bind fun z => z.departureIndex? d xs) = some k := by
  exact EventProof.legacy_formal_iff_departure xs n k d

/-- S1 的刻画：种子 `n` 归四段，当且仅当最大延伸枢恰三段，且某侧首个几何定位落在第三成核段。 -/
theorem fourSeg_iff_shape (xs : List (Seg P)) (n : Nat) :
    legacyClassAt xs n = some .fourSeg ↔
      extRun xs n = 3 ∧ ∃ d : Dir,
        ((Center.window? xs n (n + 3)).bind fun z => z.firstShapeIndex? d xs) = some (n + 2) := by
  exact TallyProof.fourSeg_iff_shape xs n

/-- 逐类主线检查恒通过（推论：由 `legacy_formal_iff_departure`、`fourSeg_iff_shape` 与 `thirdAt` 定义）。 -/
theorem mainlineAgrees_of_hit (xs : List (Seg P)) (n : Nat) (h : ScanHit P)
    (hh : legacyScanHit? xs n = some h) : mainlineAgrees xs n h = true := by
  exact TallyProof.mainlineAgrees_of_hit xs n h hh

/-- 推论：主线违例数恒为 0。到数据层只检执行体是否偏离 Lean 定义。 -/
theorem mainlineViolations_eq_zero (xs : List (Seg P)) : mainlineViolations xs = 0 := by
  exact TallyProof.mainlineViolations_eq_zero xs

/-- 事件级一致类等价于存在种子的主线 `departureIndex?`（推论）。 -/
theorem eventClass_formal_iff (xs : List (Seg P)) (k : Nat) (d : Dir) :
    ((k, d) ∈ legacyEvents xs ∧ eventClass xs (k, d) = .formal) ↔
      ∃ n < xs.length,
        ((Center.window? xs n (n + extRun xs n)).bind fun z => z.departureIndex? d xs) = some k := by
  exact EventProof.eventClass_formal_iff xs k d

/-- 共端交替（`Zigzag`，含零长度段）上旧命中恰在 `z.stop - 1`，离开侧由 `xs[z.stop]` 的方向决定。
有界证据：`cex_enum.py` C3（290,154 条）。 -/
theorem zigzag_legacyHit_eq (zz : Zigzag P) (n : Nat) :
    (legacyScanHit? zz.val.items n).map (fun h => (h.z, h.k, h.side)) =
      (Center.window? zz.val.items n (n + extRun zz.val.items n)).bind fun z =>
        zz.val.items[z.stop]?.map fun s => (z, z.stop - 1, s.dir.flip) := by
  exact TallyProof.zigzag_legacyHit_eq zz n

/-- 推论：共端交替上没有非候选位置（S2 的深度 0 回归闸以 `Zigzag` 为前提）。 -/
theorem zigzag_no_nonCandidate (zz : Zigzag P) (n : Nat) :
    legacyClassAt zz.val.items n ≠ some .nonCandidate := by
  exact TallyProof.zigzag_no_nonCandidate zz n

/-- 推论：共端交替上 S1、S3 由 `extRun` 决定，S2 = 0。有界证据：复核工位 `rev_math_check.py` C（285,266 条）。 -/
theorem zigzag_tally_eq_extRun (zz : Zigzag P) :
    legacyTally zz.val.items =
      (((List.range zz.val.items.length).filter fun n =>
          decide (4 ≤ extRun zz.val.items n ∧ n + extRun zz.val.items n < zz.val.items.length)).length,
       ((List.range zz.val.items.length).filter fun n =>
          decide (extRun zz.val.items n = 3 ∧ n + 3 < zz.val.items.length)).length,
       0) := by
  exact TallyProof.zigzag_tally_eq_extRun zz

end Pending

end Chan.Audit.Separation.Fm60bLegacyTally

#print axioms Chan.Audit.Separation.Fm60bLegacyTally.dd02_T_eq_legacyScanHit
#print axioms Chan.Audit.Separation.Fm60bLegacyTally.legacyClass_ne_other
#print axioms Chan.Audit.Separation.Fm60bLegacyTally.nonZigzag_nonCandidate_at_depth0
#print axioms Chan.Audit.Separation.Fm60bLegacyTally.dedupe_minSeed_disagrees
