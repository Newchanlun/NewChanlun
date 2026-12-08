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
open Chan.Audit.Math.SegmentBoundaryRefutation (risingChainPens)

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

end Chan.Audit.Separation.SegmentRuleSeparation
