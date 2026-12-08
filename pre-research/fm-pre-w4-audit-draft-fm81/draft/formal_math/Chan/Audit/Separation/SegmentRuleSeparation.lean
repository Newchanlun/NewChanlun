module

public import Chan.Audit.Math.SegmentBoundaryRefutation
public import Chan.Audit.Literal.OrderAndCenter

/-!
# B-6：同一笔表上的分段规则与撤回次序（#2627）

固定输入由点 K 线走主干消包含和成笔。读数属于所列候选、前缀或起点。
-/

@[expose] public section

namespace Chan.Audit.Separation.SegmentRuleSeparation

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order Chan.Audit.Literal
open Chan.Audit.Math.SegmentBoundaryRefutation (point risingChainBars risingChainPens)

/-- 每行记录原笔列的首末闭下标和确认方式。 -/
def cuts (cfg : SegRuleConfig) (ps : List (Pen Int)) (start : Nat := 0) :=
  (segmentTrace cfg ps start).map fun s => (s.firstPen, s.penSpan.last, s.endedBy)

/-- 沿用 W9 的顶点，从原始 K 线重建笔。 -/
def w9Pens := risingChainPens 0 [10, 5, 20, 10, 18, 12]

/-- 沿用 W9Pivot 的顶点，从原始 K 线重建笔。 -/
def w9PivotPens := risingChainPens 0 [30, 4, 16, 1, 20, 6, 15, 5]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- B-6：W9 数据的无缺口候选，在主配置未确认、任三笔配置确认。
固定非主的极值顶点配置再对照一次，在固定候选上只换确认门。 -/
theorem w9_confirm_controls :
    segmentBreak .main .up (w9Pens.take 3) (w9Pens.drop 3) = none ∧
    segmentBreak ⟨.anyThreePens, .eachTurningPoint⟩ .up
      (w9Pens.take 3) (w9Pens.drop 3) = some .noGap ∧
    segmentBreak ⟨.thirdPenBreaksFirst, .extremeVertex⟩ .up
      (w9Pens.take 3) (w9Pens.drop 3) = none ∧
    segmentBreak ⟨.anyThreePens, .extremeVertex⟩ .up
      (w9Pens.take 3) (w9Pens.drop 3) = some .noGap ∧
    cuts .main w9Pens = [(0, 4, none)] ∧
    cuts ⟨.anyThreePens, .eachTurningPoint⟩ w9Pens = [(0, 2, some .noGap), (3, 5, none)] := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- B-6：在 W9Pivot 上固定任三笔确认，只换顶点门。四号候选笔未创新高；
逐转折点臂在此切开，极值顶点臂保留为开放段。 -/
theorem w9pivot_same_confirmation_different_pivots :
    isExtremeVertex .up (w9PivotPens.take 5) = false ∧
    cuts ⟨.anyThreePens, .eachTurningPoint⟩ w9PivotPens = [(0, 4, some .noGap), (5, 7, none)] ∧
    cuts ⟨.anyThreePens, .extremeVertex⟩ w9PivotPens = [(0, 6, none)] := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- B-6：W9 同一笔列在起点 0 和起点 3 都有开放段，输出的末笔下标不同。
这是指定起点的具体读数，不是延拓收敛或跨起点等价定理。 -/
theorem w9_start_changes_open_cut :
    cuts .main w9Pens 0 = [(0, 4, none)] ∧
    cuts .main w9Pens 3 = [(3, 5, none)] := by
  decide +kernel

/-- 构造一条缺口后由最后一笔同时创新高和完成第二列底分型的测试行情。 -/
def rollbackPens := risingChainPens 0 [10, 5, 30, 20, 27, 15, 24, 17, 32]

/-- 将真实成笔结果投影到字面层的笔端点载体。 -/
def literalStrokes (ps : List (Pen Int)) : List PenStroke :=
  ps.map fun p => ⟨p.start.pivot.extreme, p.stop.pivot.extreme⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- B-6、附录条目 2：候选三笔后有向上缺口；第九笔的终价 128 超过分界价 120。
在这个候选上，八笔时未确认，九笔时主线先判分型而确认，先撤回的主干观察器拒绝。
非主配置在这个固定分界的 segmentBreak 内只切换观察器，未执行顶点门筛选。 -/
theorem rollback_priority_on_same_pen :
    rollbackPens.map (fun p => p.stop.pivot.extreme) = [40, 20, 120, 80, 108, 60, 96, 68, 128] ∧
    segmentBreak .main .up (rollbackPens.take 3) ((rollbackPens.take 8).drop 3) = none ∧
    segmentBreak .main .up (rollbackPens.take 3) (rollbackPens.drop 3) = some .secondFractal ∧
    segmentBreak ⟨.thirdPenBreaksFirst, .extremeVertex⟩ .up
      (rollbackPens.take 3) (rollbackPens.drop 3) = none ∧
    (cuts .main rollbackPens).head? = some (0, 2, some .secondFractal) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- B-6、附录条目 2：同一末笔也保留在锁定字面层的截停前缀内；
字面层八笔不确认，九笔确认。本例区分的是先撤回观察器与主线，而不是主线与此锁定字面谓词。 -/
theorem locked_literal_keeps_breaking_pen :
    (segTakeThroughNewExtreme .up 120 (literalStrokes (rollbackPens.drop 3))).length = 6 ∧
    segPairConfirmsDestructionBool .up (literalStrokes (rollbackPens.take 3))
      (literalStrokes ((rollbackPens.take 8).drop 3)) = false ∧
    segPairConfirmsDestructionBool .up (literalStrokes (rollbackPens.take 3))
      (literalStrokes (rollbackPens.drop 3)) = true := by
  decide +kernel

/-- P0-5 的无缺口端点链。分界后第二笔到 12 时创新高，到 8 时只等于候选顶。 -/
def noGapRollbackPens (secondTip : Int) := risingChainPens 0 [1, 0, 2, 1, secondTip, 0]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- B-6、B-9、附录条目 2：在三笔分界处，主线先撤回被第二笔创新高越过的候选，
锁定字面版仍由第三笔对首笔末价的破位确认。第二笔只到分界同价的正控，两臂均确认。
这是无缺口的读数，不以有缺口同笔优先次序解释。 -/
theorem plan_no_gap_third_pen_does_not_revive_mainline :
    let crossed := noGapRollbackPens 3
    let tied := noGapRollbackPens 2
    crossed.map (fun p => (p.start.pivot.extreme, p.stop.pivot.extreme)) =
      [(0, 4), (4, 0), (0, 8), (8, 4), (4, 12), (12, 0)] ∧
    tied.map (fun p => (p.start.pivot.extreme, p.stop.pivot.extreme)) =
      [(0, 4), (4, 0), (0, 8), (8, 4), (4, 8), (8, 0)] ∧
    segmentBreak .main .up (crossed.take 3) (crossed.drop 3) = none ∧
    segPairConfirmsDestructionBool .up (literalStrokes (crossed.take 3))
      (literalStrokes (crossed.drop 3)) = true ∧
    segmentBreak .main .up (tied.take 3) (tied.drop 3) = some .noGap ∧
    segPairConfirmsDestructionBool .up (literalStrokes (tied.take 3))
      (literalStrokes (tied.drop 3)) = true ∧
    cuts .main crossed = [(0, 4, none)] ∧
    cuts .main tied = [(0, 2, some .noGap), (3, 5, none)] := by
  decide +kernel

/-- P1-1：用同一合成行情的三根向下笔作特征元素，不将该列表命名为已确认线段。 -/
def planFeatureInput : List (FeatureElem Int) :=
  let bars := (risingChainBars (-3) [-1, -2, 0, -1, 0]).map fun b => point (-b.lo)
  featureSeq .up (parsePens oldPenRule (klineNormalize ⟨.down⟩ bars))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- B-6、附录 P1-1：同侧列的末两个特征元素共低点，主干固定向上合并保留高点 8；
字面顺序算法读到局部下行而保留高点 4。这里只比较包含标准化，不判段或转折。 -/
theorem plan_p1_1_containment_direction :
    planFeatureInput.map (fun e => (e.range.lo, e.range.hi)) = [(4, 12), (0, 8), (0, 4)] ∧
    (stdFeatureSeq .up planFeatureInput).map (fun e => (e.range.lo, e.range.hi)) =
      [(4, 12), (0, 8)] ∧
    (segMergeCharElems true (planFeatureInput.map fun e => ⟨e.range.lo, e.range.hi⟩)).map
      (fun e => (e.lo, e.hi)) = [(4, 12), (0, 4)] := by
  decide +kernel

end Chan.Audit.Separation.SegmentRuleSeparation
