module

public import Chan.Defs.Base.Segment
public import Chan.Audit.Literal.PenAndSegment

/-!
# B-6：指定候选分界的禁包含反例（#2627）

输入从点价行情消包含并成笔；字面层只接收从主干笔上投影出的特征区间。
-/

@[expose] public section

namespace Chan.Audit.Math.SegmentBoundaryRefutation

open Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order Chan.Audit.Literal

/-- 整数点价作为一根 K 线。 -/
def point (x : Int) : Bar Int := ⟨x, x, le_refl _⟩

/-- 首笔向上的测试行情：端点价放大四倍，相邻端点间插三根严格单调的点 K 线。
左翼高于首底，右翼在末端极值的内侧。 -/
def risingChainBars (start : Int) (ends : List Int) : List (Bar Int) :=
  let (rev, _, wing) := ends.foldl (fun (acc, a, _) b =>
    (([4*b, 3*b+a, 2*b+2*a, b+3*a] : List Int) ++ acc, b,
      4*b + (if a < b then -1 else 1))) ([4*start, 4*start+1], start, 4*start+1)
  (wing :: rev).reverse.map point

/-- 按同一主干老笔规则从测试行情取笔。 -/
def risingChainPens (start : Int) (ends : List Int) : List (Pen Int) :=
  parsePens oldPenRule (klineNormalize ⟨.up⟩ (risingChainBars start ends))

/-- 跨界包含的点价见证经主干解析得到的八笔。 -/
def pens := risingChainPens 0 [8, 4, 12, 5, 20, 3, 11, 1]

/-- 从主干提取特征元素，只向字面层传输原始区间。 -/
def features (ps : List (Pen Int)) : List KBar :=
  (featureSeq .up ps).map fun e => ⟨e.range.lo, e.range.hi⟩

/-- 五笔候选的左侧特征列。 -/
def before := features (pens.take 5)
/-- 五笔候选的右侧特征列。 -/
def after := features (pens.drop 5)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- B-6：五笔与三笔之间的同一候选上，全局合并判为顶分型，分界禁合并不判为顶分型；
主线仍在五笔处以无缺口规则确认。字面层的顶分型读数不是主线确认谓词。 -/
theorem case1_boundary_results :
    pens.map (fun p => (p.start.pivot.extreme, p.stop.pivot.extreme)) =
      [(0, 32), (32, 16), (16, 48), (48, 20), (20, 80), (80, 12), (12, 44), (44, 4)] ∧
    before.map (fun b => (b.lo, b.hi)) = [(16, 32), (20, 48)] ∧
    after.map (fun b => (b.lo, b.hi)) = [(12, 80), (4, 44)] ∧
    b6_validCase1BoundaryBool before after = true ∧
    b6_hasTopFractalAtRaw (b6_mergeCharSeqGlobalLiteral before after) before.length = true ∧
    b6_hasTopFractalAtRaw (b6_mergeCharSeqSplitAtBoundary before after) before.length = false ∧
    ((segmentTrace .main pens 0).head?.map (fun s => (s.penSpan.last, s.endedBy))) =
      some (4, some .noGap) := by
  decide +kernel

/-- B-6：上述笔序列的候选分界否定两种字面处理恒等。 -/
theorem refute_b6_case1IgnoreBoundaryBanEquivLiteral :
    ¬ b6_case1IgnoreBoundaryBanEquivLiteral := by
  intro h
  have hEq := h before after case1_boundary_results.2.2.2.1
  rw [case1_boundary_results.2.2.2.2.1, case1_boundary_results.2.2.2.2.2.1] at hEq
  contradiction

end Chan.Audit.Math.SegmentBoundaryRefutation
