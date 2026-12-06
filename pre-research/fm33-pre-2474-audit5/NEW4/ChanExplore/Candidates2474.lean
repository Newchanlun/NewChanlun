import ChanExplore.AbsorbB
import ChanExplore.Lesson81
import ChanExplore.Combo
import ChanExplore.OldDoctrine

namespace FM33.Table2474

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
variable {P : Type _} [LinearOrder P]

/-- 统一判例表输出项：`(起点笔下标, 终点顶点下标, 终结方式)`。
对未并入的候选，终点顶点即 `firstPen + 3 + more.length`；对并入候选，直接取回填后的原始顶点 `endVertex`。 -/
abbrev SegRow := Nat × Nat × Option SegTermKind

def projSegs (ss : List (Segment P)) : List SegRow :=
  ss.map fun s => (s.firstPen, s.firstPen + 3 + s.more.length, s.endedBy)

def projRows (rs : List (FM33.Absorb.Row P)) : List SegRow :=
  rs.map fun r => (r.seg.firstPen, r.endVertex, r.seg.endedBy)

/-- 候选 2：纯分型确认，新段直接从原始笔列解析（不做并入，沿用 `Segment.lean` 选点骨架）。 -/
def nextSegmentPure (i : Nat) (pens : List (Pen P)) : Option (Segment P) :=
  match pens with
  | p :: _ =>
    let sizes := (List.range ((pens.length - 1) / 2)).map (fun n => 3 + 2 * n)
    let confirmed := sizes.findSome? fun n =>
      let chunk := pens.take n
      match FM33.Absorb.breakPure p.dir chunk (pens.drop n) with
      | none => none
      | reason@(some _) => segmentOfPens i reason chunk
    confirmed.orElse fun _ => sizes.reverse.findSome? (fun n => segmentOfPens i none (pens.take n))
  | [] => none

def segmentTracePure (pens : List (Pen P)) (start : Nat) : List (Segment P) :=
  let remaining := pens.drop start
  walk start remaining remaining.length
where
  walk (i : Nat) (rest : List (Pen P)) : Nat → List (Segment P)
    | 0 => []
    | fuel + 1 =>
      match nextSegmentPure i rest with
      | none => []
      | some s =>
        let n := 3 + s.more.length
        if s.endedBy.isSome then s :: walk (i + n) (rest.drop n) fuel else [s]

/-- 候选 5 配置：只认新极值臂。 -/
def extremeCfg : SegRuleConfig := ⟨.thirdPenBreaksFirst, .extremeVertex⟩

/-- 候选 1：现行主线（`Chan.Defs.Base.Segment`）。 -/
def runC1 (pens : List (Pen P)) (start : Nat := 0) : List SegRow :=
  projSegs (segmentTrace .main pens start)

/-- 候选 2：纯分型加新段从原始笔列解析。 -/
def runC2 (pens : List (Pen P)) (start : Nat := 0) : List SegRow :=
  projSegs (segmentTracePure pens start)

/-- 候选 3：首笔并入（M4a），按确认时刻取候选。 -/
def runC3 (pens : List (Pen P)) (start : Nat := 0) : List SegRow :=
  projRows (FM33.Absorb.trace pens start)

/-- 候选 4：首笔与确认笔并入（M4b），按确认时刻取候选。 -/
def runC4 (pens : List (Pen P)) (start : Nat := 0) : List SegRow :=
  projRows (FM33.Absorb.B.traceB pens start)

/-- 候选 5：只认新极值臂（`.extremeVertex`）。 -/
def runC5 (pens : List (Pen P)) (start : Nat := 0) : List SegRow :=
  projSegs (segmentTrace extremeCfg pens start)

/-- 候选 6：第 81 课观察器变体（第二种情况先认分型）。 -/
def runC6 (pens : List (Pen P)) (start : Nat := 0) : List SegRow :=
  projSegs (FM33.Lesson81.segmentTrace81 .main pens start)

/-- 候选 7：组合候选（M4b + 按确认时刻取 + 第二种情况先认分型）。 -/
def runC7 (pens : List (Pen P)) (start : Nat := 0) : List SegRow :=
  projRows (FM33.Combo.traceB81 pens start)

/-- 候选 8：旧教义（`xianduan.md` v2.6，含 §4 G-4 `strict` 缺口封闭）。 -/
def runC8 (pens : List (Pen P)) (start : Nat := 0) : List SegRow :=
  projSegs (FM33.OldDoctrine.trace .doctrine pens start)

/-- 候选 8b（对照臂）：旧教义关闭 §4 G-4 `closed_by_c`，纯按 §7.1 第 4 条 a-b 判缺口。 -/
def runC8b (pens : List (Pen P)) (start : Nat := 0) : List SegRow :=
  projSegs (FM33.OldDoctrine.trace .noGapClosure pens start)

end FM33.Table2474
