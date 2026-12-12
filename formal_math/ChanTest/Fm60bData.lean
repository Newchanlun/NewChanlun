module

public import Chan.Exec.Machine
public import ChanTest.Fm60bKernelCases

/-!
# FM-60b：读 FM-61 的同一张前缀快照（#2757）

段、笔和分型都保留原 K 线闭跨度；`raw` 是底层段边界，`marks` 是本层切点。
同一窗口里不同种子可命中同一事件。读数器同时返回逐项身份和两组计数，
以便外部核对分母。案例号、行情日期、复权方式和原文比较不进入结构判据。
-/

@[expose] public section

namespace ChanTest.Fm60bData

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level Chan.Exec
open Chan.Audit.Separation.Fm60bLegacyTally

def config (initial : Dir) (pen : PenRule) (same : Bool) : ExecConfig.{0} :=
  ⟨⟨initial⟩, ⟨pen, .preferEarlier⟩, .main, 0,
    if same then Fm60bKernelCases.rS else Fm60bKernelCases.rC, .firstSegment⟩

def sideCode (d : Dir) : Nat :=
  match d with
  | .down => 0
  | .up => 1

def classCode (c : LegacyClass) : Nat :=
  match c with
  | .formal => 0
  | .fourSeg => 1
  | .nonCandidate => 2
  | .other => 3

def counts (t : Nat × Nat × Nat) : List Nat := [t.1, t.2.1, t.2.2]

/-- 起笔方向、来源闭跨度、入口、出口、低、高。 -/
def segment (s : Seg Int) : List Int :=
  [Int.ofNat (sideCode s.dir), s.source.first, s.source.last, s.entry, s.exit, s.range.lo, s.range.hi]

structure LayerReading where
  raw : List Nat
  marks : List Nat
  segments : List (List Int)
  cores : List (List Int)
  runs : List Nat
  flags : List Bool
  hits : List (List Nat)
  events : List (List Nat)
  seedCounts : List Nat
  eventCounts : List Nat
  violations : Nat

/-- `cores` 为三段窗口的起点和核上下界，不能直接按行数推算同级枢账的长度。
命中行：[种子、最大延伸枢终点、离开、方向、类别]。事件行：[离开、方向、类别]。
类别编号分别为 0 正式、1 四段、2 非候选；3 是不应出现的兜底构造子。 -/
def layer (v : LevelView Int) : LayerReading :=
  let xs := v.1.items
  let seeds := List.range xs.length
  { raw := v.1.raw
    marks := v.2
    segments := xs.map segment
    cores := seeds.filterMap fun n =>
      (Center.window? xs n (n + 3)).map fun z => [Int.ofNat n, z.core.lo, z.core.hi]
    runs := seeds.map (extRun xs)
    flags := [altB xs, strictPriceDirB xs, exitJoinedB xs, zigzagB xs]
    hits := seeds.filterMap fun n =>
      (legacyScanHit? xs n).map fun h =>
        [n, h.z.stop, h.k, sideCode h.side, classCode (classifyHit h.z h.k)]
    events := (legacyEvents xs).map fun e =>
      [e.1, sideCode e.2, classCode (eventClass xs e)]
    seedCounts := counts (legacyTally xs)
    eventCounts := counts (eventTally xs)
    violations := mainlineViolations xs }

/-- 从行情段行单独读取两个来源坐标，去掉起笔方向和价位。 -/
def rowSource (row : List Int) : List Int := (row.drop 1).take 2

def spanSource (s : Span) : List Int := [Int.ofNat s.first, Int.ofNat s.last]

/-- 窗口 [i,j) 有 j-i 行、j+1-i 个底层边界。对照同层行情输出逐项定位，
包括右端缺失的回试；不以复用同一切片的另一份窗口读数作预期。 -/
theorem machineRead_sources (c : ExecConfig.{0}) (h : List (Bar Int))
    (depth i j k : Nat) (side : Dir) (v : LevelView Int) (x : Observed Int)
    (stage : execStage c h depth = some (some v))
    (observed : machineRead c h depth i j side k = .observed x) :
    (∀ t, x.covered.baseEdges[t]? =
      if t < j + 1 - i then (layer v).raw[i + t]? else none) ∧
    (∀ t, x.covered.bars[t]?.map spanSource =
      if t < j - i then (layer v).segments[i + t]?.map rowSource else none) ∧
    x.leave.map spanSource = (layer v).segments[k]?.map rowSource ∧
    x.back.map spanSource = (layer v).segments[k + 1]?.map rowSource := by
  rw [machineRead, stage] at observed
  simp only [classifyRead, readAcc] at observed
  cases hw : CenterAcc.ofWindow? v.1.items i j with
  | none => simp [hw] at observed
  | some a =>
    simp only [hw, Option.map_some, Status.observed.injEq] at observed
    subst x
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t
      simp only [originPart, layer, List.extract_eq_take_drop, List.getElem?_take,
        List.getElem?_drop]
    · intro t
      simp only [originPart, layer, List.getElem?_map, List.extract_eq_take_drop,
        List.getElem?_take, List.getElem?_drop, Option.map_map]
      split <;> rfl
    · simp only [layer, List.getElem?_map, Option.map_map]
      rfl
    · simp only [layer, List.getElem?_map, Option.map_map]
      rfl

/-- 合并 K 行保留来源、低高价原始下标及低高价；分型行保留顶底、来源、极值时点、
极值、边沿；笔行保留方向、两极值跨度、终点右翼结束位置及低高价。 -/
structure Reading where
  merged : List (List Int)
  fractals : List (List Int)
  pens : List (List Int)
  base : List (List Int)
  cuts : List (List Nat)
  layers : List LayerReading

/-- 实有层是深度 0 至 cuts.length（含顶层）。多查一层以区分缺层和无效塔。 -/
def read (c : ExecConfig.{0}) (withTower : Bool) (s : Snapshot Int) : Option Reading := do
  let missing ← snapshotStage c s (s.cuts.length + 1)
  guard missing.isNone
  let depths := if withTower then List.range (s.cuts.length + 1) else []
  let layers ← depths.mapM fun d =>
    (snapshotStage c s d).bind fun view => view.map layer
  return {
    merged := s.merged.map fun m =>
      [Int.ofNat m.source.first, m.source.last, m.lowAt, m.highAt, m.range.lo, m.range.hi]
    fractals := s.fractals.map fun f =>
      [if f.kind = .top then 1 else 0, f.source.first, f.source.last,
       f.extremeAt, f.extreme, fractalEdge f]
    pens := s.pens.map fun p =>
      [Int.ofNat (sideCode p.dir), p.source.first, p.source.last,
       p.stop.pivot.source.last, p.range.lo, p.range.hi]
    base := s.base.items.map segment
    cuts := if withTower then s.cuts else []
    layers := layers }

/-- 以相同输入做批量重算或增量后读取，读数相等；每次输入只含当时可见的 K 线。 -/
theorem read_refines (c : ExecConfig.{0}) (withTower : Bool) (h : List (Bar Int)) :
    read c withTower ((execMachine c).eval h) = read c withTower (batchSnapshot c h) := by
  rw [execMachine_refines c h]

/-- D11 比较合并前的两根 K；相触不等于包含，包含允许端点相等。 -/
def inclusion? (bars : List (Bar Int)) : Option Bool :=
  match bars.reverse with
  | b :: a :: _ => some (decide (hasInclusion a b))
  | _ => none

end ChanTest.Fm60bData
