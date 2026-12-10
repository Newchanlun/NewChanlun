module

public import Chan.Proofs.CanonicalTowerHistory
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
   `legacy_formal_iff_departure`（主定理）及其推论待证。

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
待证 `eventClass_formal_iff`）；否则存在种子归四段即四段；否则非候选。 -/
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

/-! ## 九、N 型命题（不涉规则，对一切线序 `P`）：前两条已证，其余待证（FM-60b 验收之外的候选目标，交证明工位或研究库） -/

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
