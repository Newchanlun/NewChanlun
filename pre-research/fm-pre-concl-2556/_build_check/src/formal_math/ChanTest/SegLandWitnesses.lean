module

public import ChanTest.SegLandCases

/-!
# 线段主配置边界反例与管线非空真内核见证（#2517）

本模块给出三组 Lean 内核验证见证（以 `decide +kernel` 或直接构造证明）：

1. 不共端笔表反例（来自 `#2500` 设计独审 `TraceCounter.lean`）：
   修改下标 4 笔的起分型破坏 `penLinks` 后，该笔表落于线段主配置笔表前提之外。
   主干 `segmentTrace .main` 输出两条向下的段，原切片为 `[0, 3)` 与 `[8, 11)`；
   `parseSegments .main` 将方向整为下、上，因而不等于 `(segmentTrace .main ...).map Segment.toSeg`，
   但入口价、出口价、包络与来源仍逐项保持（由 `parseSegments_preserves_fields` 保证）。
2. 无缺口确认条件的析取反例（来自定义 PR `#2522` 验收 `Tie.lean`）：
   在另一张不共端笔表上，后列第七笔进入时 `firstTurn` 为 `false`，更新同侧栈后 `turned` 为 `true`；
   该反向笔从 5 到 2，未破 `base = 1`，仍由转折分支确认，主干 `segmentBreak .main` 与 `segmentTrace .main` 均确认该段；
   并附带核验三项具体事实：非主配置 `⟨.thirdPenBreaksFirst, .extremeVertex⟩` 在 `nonmainPost 0`
   与 `nonmainPost 1` 上的确认差异、`observeBreakMain` 在同向笔 `5 → 0` 上返回 `none`，
   以及 `markFirstAbsorb` 在 `tiePost.tail` 追加两笔后游标由 `4` 变为 `8`。
3. 取笔管线非空真见证：
   - 沿用取笔桥的十一笔合成折线 `sample79Bars`：在七组涵盖旧笔、新笔、六 K 笔、不共享 K 线笔与两种破平策略、
     两种包含初向的配置上均产 11 笔、3 段（2 段已确认、1 段开放）；在 `⟨.up⟩`、`oldPenRule` 与默认取早上，
     在该取笔输出上同时验证全行原切片有效、相邻接续及方向、全记录等式、燃料 20 的等式、九笔中已确认段在十一笔中的前缀关系，以及所列越界结果；
   - 第 81 课图二 g（`v81_2g`）：在 `⟨.up⟩`、`oldPenRule` 与默认取早上产 9 笔、3 段
     （`[0, 3)` 第二种确认、`[3, 6)` 无缺口确认、`[6, 9)` 开放），验证全行原切片有效、相邻接续及方向、
     `segmentBase` 全记录等式、燃料 15 的等式、九笔的两条已确认段在十一笔延长表中仍是完整记录前缀，以及 `start = 9` 返回空。
-/

@[expose] public section

namespace ChanTest.SegLandWitnesses

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open Chan.Proofs.PenBridge
open Chan.Proofs.SegLand
open ChanTest.SegLandCases

/-! ## 一、`#2500` 设计独审不共端笔表反例 -/

/-- 由整数顶点按四倍放大插值构造点 K 线（复用 `#2500` 设计独审 `TraceCounter.lean` 构造）。 -/
def rawBarsInt (vertices : List Int) : List (Bar Int) :=
  let edges := vertices.zip vertices.tail
  match edges.head?, edges.getLast? with
  | some (a, b), some (y, z) =>
    let pt (x : Int) : Bar Int := ⟨x, x, le_rfl⟩
    [pt (2 * a + 2 * b)] ++
    edges.flatMap (fun (u, v) =>
      [pt (4 * u), pt (3 * u + v), pt (2 * u + 2 * v), pt (u + 3 * v)]) ++
    [pt (4 * z), pt (2 * y + 2 * z)]
  | _, _ => []

/-- 经主干 `klineNormalize ⟨.up⟩` 与 `parsePens oldPenRule` 解析整数顶点折线。 -/
def pensOfInt (vertices : List Int) : List (Pen Int) :=
  parsePens oldPenRule (klineNormalize ⟨.up⟩ (rawBarsInt vertices))

/-- 尝试将起分型首下标加一；仍满足异类和至少三根的间距时返回新笔，否则返回原笔。 -/
def moveHead (p : Pen Int) : Pen Int :=
  let a := { p.start.pivot with first := p.start.pivot.first + 1 }
  if h : a.kind ≠ p.stop.pivot.kind ∧ a.first + 3 ≤ p.stop.pivot.first then
    ⟨⟨a, none, by simp⟩, ⟨p.stop.pivot, some a, by simpa using h⟩, rfl⟩
  else p

/-- `#2500` 设计独审所用的顶点列（第 79 课上图折线）。 -/
def counterVerts : List Int := [9, 5, 8, 4, 12, 5, 9, 7, 11, 4, 6, 1]

/-- 修改下标 4 笔后的不共端笔表（位于 `penLinks` 笔表前提之外）。 -/
def counterPens : List (Pen Int) :=
  (pensOfInt counterVerts).modify 4 moveHead

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
/-- `counterPens` 不满足相邻共端前提 `penLinks`。 -/
theorem witness_unlinked_counterexample_not_chain :
    ¬ counterPens.IsChain penLinks := by
  intro h
  have h34 : penLinks (counterPens[3]'(by decide +kernel)) (counterPens[4]'(by decide +kernel)) :=
    List.isChain_iff_getElem.mp h 3 (by decide +kernel)
  have hne : (counterPens[3]'(by decide +kernel)).stop.pivot ≠
      (counterPens[4]'(by decide +kernel)).start.pivot := by
    decide +kernel
  exact hne h34

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
/-- 在不共端笔表 `counterPens` 上，主干 `segmentTrace .main` 输出两条向下的段，
半开原切片分别为 `[0, 3)` 与 `[8, 11)`；`parseSegments .main` 将方向整为下、上，
因而全记录不相等，但端价、包络与来源逐项保持。 -/
theorem witness_unlinked_counterexample_trace_and_parse :
    let rows := segmentTrace .main counterPens 0
    rows.map (fun s => (s.firstPen, s.firstPen + 3 + s.more.length, s.a.dir)) =
      [(0, 3, .down), (8, 11, .down)] ∧
    (parseSegments .main counterPens 0).items.map Seg.dir = [.down, .up] ∧
    (parseSegments .main counterPens 0).items ≠ rows.map Segment.toSeg ∧
    (parseSegments .main counterPens 0).items.map (fun s => (s.entry, s.exit, s.range, s.source)) =
      (rows.map Segment.toSeg).map (fun s => (s.entry, s.exit, s.range, s.source)) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, parseSegments_preserves_fields .main counterPens 0⟩
  intro he
  have hd := congrArg (List.map Seg.dir) he
  have h1 : (parseSegments .main counterPens 0).items.map Seg.dir = [.down, .up] := by decide +kernel
  have h2 : ((segmentTrace .main counterPens 0).map Segment.toSeg).map Seg.dir = [.down, .down] := by decide +kernel
  rw [h1, h2] at hd
  contradiction

/-! ## 二、定义 PR `#2522` 验收 `Tie.lean` 见证 -/

/-- 构造单点合并 K 线（复用 `#2522` 验收 `Tie.lean` 构造）。 -/
def tiePoint (x : Int) (n : Nat) : MergedBar Int :=
  .singleton ⟨x, x, le_rfl⟩ n

/-- 构造以 `x` 为极值、左根下标为 `i` 的底分型（`.up`）或顶分型（`.down`）。 -/
def tieVertex (d : Dir) (x : Int) (i : Nat) : LocalFractal Int :=
  match d with
  | .up => ⟨i, tiePoint (x + 1) i, tiePoint x (i + 1), tiePoint (x + 1) (i + 2), .bottom, by
      simp [tiePoint, MergedBar.singleton, classifyTriple, Bar.strictUp, Bar.strictDown]⟩
  | .down => ⟨i, tiePoint (x - 1) i, tiePoint x (i + 1), tiePoint (x - 1) (i + 2), .top, by
      simp [tiePoint, MergedBar.singleton, classifyTriple, Bar.strictUp, Bar.strictDown]⟩

/-- 由起始方向、起始下标与顶点序列构造交替分型列。 -/
def tieVertices (d : Dir) (i : Nat) : List Int → List (LocalFractal Int)
  | [] => []
  | x :: xs => tieVertex d x i :: tieVertices d.flip (i + 4) xs

/-- 由起始方向与顶点序列经 `connectPivots` 构造笔列。 -/
def tieFromDir (d : Dir) (xs : List Int) : List (Pen Int) :=
  match tieVertices d 0 xs with
  | [] => []
  | a :: as => connectPivots ⟨a, none, by simp⟩ as

/-- 构造指定下标 `i`、方向 `d`、起止价 `a` 到 `b` 的单笔列表。 -/
def tieOnePen (i : Nat) (d : Dir) (a b : Int) : List (Pen Int) :=
  match tieVertices d i [a, b] with
  | v :: vs => connectPivots ⟨v, none, by simp⟩ vs
  | [] => []

/-- `Tie.lean` 前缀三笔：`0 → 3 → 1 → 5`（向上段）。 -/
def tiePre : List (Pen Int) :=
  tieFromDir .up [0, 3, 1, 5]

/-- `Tie.lean` 不共端后列七笔：`5→1, 1→3, 6→1, 1→4, 6→3, 3→5, 5→2`。 -/
def tiePost : List (Pen Int) :=
  tieOnePen 12 .down 5 1 ++ tieOnePen 16 .up 1 3 ++ tieOnePen 20 .down 6 1 ++
  tieOnePen 24 .up 1 4 ++ tieOnePen 28 .down 6 3 ++ tieOnePen 32 .up 3 5 ++
  tieOnePen 36 .down 5 2

/-- `Tie.lean` 主见证：在不共端笔表上，后列第七笔进入时 `firstTurn` 为 `false`，更新同侧栈后 `turned` 为 `true`；
该反向笔从 5 到 2，未破 `base = 1`，仍由转折分支确认。 -/
theorem witness_tie_unlinked_latched_confirm :
    ¬ (tiePre ++ tiePost).IsChain penLinks ∧
    segmentBreak .main .up tiePre (tiePost.take 6) = none ∧
    segmentBreak .main .up tiePre (tiePost.take 7) = some .noGap ∧
    tiePost.getLast?.map (·.start.pivot.extreme) = some 5 ∧
    tiePost.getLast?.map (·.stop.pivot.extreme) = some 2 ∧
    tiePost.head?.map (·.stop.pivot.extreme) = some 1 ∧
    (segmentTrace .main (tiePre ++ tiePost) 0).map (fun s => (s.firstPen, s.more.length, s.endedBy)) =
      [(0, 0, some .noGap)] := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro h
  have h45 : penLinks ((tiePre ++ tiePost)[4]'(by decide +kernel)) ((tiePre ++ tiePost)[5]'(by decide +kernel)) :=
    List.isChain_iff_getElem.mp h 4 (by decide +kernel)
  have hne : ((tiePre ++ tiePost)[4]'(by decide +kernel)).stop.pivot ≠
      ((tiePre ++ tiePost)[5]'(by decide +kernel)).start.pivot := by
    decide +kernel
  exact hne h45

/-- `Tie.lean` 附加核验三项具体事实：
1. 非主配置 `⟨.thirdPenBreaksFirst, .extremeVertex⟩` 在 `nonmainPost 0`（破 `base = 1`）上确认、在 `nonmainPost 1`（等于 `base`）上返回 `none`；
2. `observeBreakMain` 在同向笔 `5 → 0`（方向为 `.up`）上返回 `none`；
3. `markFirstAbsorb` 在 `tiePost.tail` 上返回游标 `4`，继续追加 `2 → 5` 与 `6 → 4` 两笔后返回 `8`。 -/
theorem witness_tie_auxiliary_facts :
    let nonmainCfg : SegRuleConfig := ⟨.thirdPenBreaksFirst, .extremeVertex⟩
    let nonmainPost (x : Int) := tieOnePen 12 .down 5 1 ++ tieOnePen 16 .up 1 5 ++ tieOnePen 20 .down 5 x
    segmentBreak nonmainCfg .up tiePre (nonmainPost 0) = some .noGap ∧
    segmentBreak nonmainCfg .up tiePre (nonmainPost 1) = none ∧
    observeBreakMain .up .noGap (5 : Int) 1 0 [] [] false false (tieOnePen 0 .up 5 0) = none ∧
    (tieOnePen 0 .up 5 0).map (fun p => (p.dir == .up, p.start.pivot.extreme, p.stop.pivot.extreme)) = [(true, 5, 0)] ∧
    markFirstAbsorb .up (5 : Int) 1 1 1 0 tiePost.tail = 4 ∧
    markFirstAbsorb .up (5 : Int) 1 1 1 0 (tiePost.tail ++ tieOnePen 40 .up 2 5 ++ tieOnePen 44 .down 6 4) = 8 := by
  decide +kernel

/-! ## 三、取笔管线非空真见证 -/

/-- 构造整数单点 K 线。 -/
def mkPt (v : Int) : Bar Int := ⟨v, v, le_rfl⟩

/-- 取 `k = 0, …, steps - 1`，以 `steps * a + (b - a) * k` 为点价，构造放大 `steps` 倍的等距 K 线，不含右端；`steps = 0` 时为空。 -/
def interpLeg (a b : Int) (steps : Nat) : List (Bar Int) :=
  (List.range steps).map fun k =>
    let v := a * (steps : Int) + (b - a) * (k : Int)
    mkPt v

/-- 将整数顶点折线展开为等步插值点 K 线序列。 -/
def polylineBars (steps : Nat) : List Int → List (Bar Int)
  | [] => []
  | [v] => [mkPt (v * (steps : Int))]
  | a :: b :: rest => interpLeg a b steps ++ polylineBars steps (b :: rest)

/-- 沿用取笔桥的十一笔合成折线 `sample79Bars`（5 步放大等距点 K 线，含首尾翼）。 -/
def sample79Bars : List (Bar Int) :=
  [mkPt 1] ++ polylineBars 5 [0, 10, 4, 12, 8, 10, 6, 8, 2, 6, 4, 8] ++ [mkPt 39]

/-- 非空真见证 1a：在 `sample79Bars` 上，七组涵盖旧笔、新笔、六 K 笔、不共享 K 线笔与两种破平策略、
两种包含初向的配置均产出 11 笔、3 段（2 段已确认、1 段开放），排除管线定理空真。 -/
theorem witness_sample79_nonvacuous_all_rules :
    let run (pol : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) :=
      let ps := parsePens r (klineNormalize pol sample79Bars) tie
      let ss := segmentTrace .main ps 0
      (ps.length, ss.length, (ss.filter fun s => s.endedBy.isSome).length)
    run ⟨.up⟩ oldPenRule .preferEarlier = (11, 3, 2) ∧
    run ⟨.up⟩ oldPenRule .preferLater = (11, 3, 2) ∧
    run ⟨.down⟩ oldPenRule .preferEarlier = (11, 3, 2) ∧
    run ⟨.up⟩ newPenRule .preferEarlier = (11, 3, 2) ∧
    run ⟨.up⟩ sixBarPenRule .preferEarlier = (11, 3, 2) ∧
    run ⟨.up⟩ (disjointFractalPenRule oldPenRule) .preferEarlier = (11, 3, 2) ∧
    run ⟨.down⟩ (disjointFractalPenRule newPenRule) .preferLater = (11, 3, 2) := by
  decide +kernel

/-- 非空真见证 1b：沿用取笔桥的十一笔合成折线 `sample79Bars`（`⟨.up⟩`、`oldPenRule` 与默认取早），
在该取笔输出上同时验证全行原切片有效、相邻接续及方向、全记录等式、燃料 20 的等式、九笔中已确认段在十一笔中的前缀关系，以及所列越界结果。 -/
theorem witness_sample79_four_properties_and_oob :
    let ps := parsePens oldPenRule (klineNormalize ⟨.up⟩ sample79Bars)
    let ss := segmentTrace .main ps 0
    ps.length = 11 ∧
    projSegs ss = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] ∧
    RawValidAll ps (modelRunRows ps 0) ∧
    ss.IsChain (fun s₁ s₂ => s₁.firstPen + 3 + s₁.more.length = s₂.firstPen ∧ s₁.a.dir ≠ s₂.a.dir) ∧
    ((segmentBase ⟨.up⟩ oldPenRule 0 .main).build sample79Bars).seq.items = ss.map Segment.toSeg ∧
    segmentTrace.walkMain ps (0 + ·) (ps.drop 0) 20 = ss ∧
    ((segmentTrace .main (ps.take 9) 0).filter fun s => s.endedBy.isSome) <+:
      (ss.filter fun s => s.endedBy.isSome) ∧
    segmentTrace .main ps 11 = [] ∧
    segmentTrace .main ps 12 = [] ∧
    (segmentBase ⟨.up⟩ oldPenRule 11 .main).build sample79Bars = ⟨⟨[], .nil⟩⟩ := by
  have h1 := pipeline_main_rawValid_and_extrema ⟨.up⟩ oldPenRule sample79Bars 0 .preferEarlier
  have h2 := pipeline_main_wellformed_and_m4_exact ⟨.up⟩ oldPenRule sample79Bars 0
  have h3 := pipeline_main_deterministic ⟨.up⟩ oldPenRule sample79Bars 0 .preferEarlier
  have h4 := pipeline_main_confirmed_stable_pen_prefix ⟨.up⟩ oldPenRule sample79Bars 9 0 .preferEarlier
  have hlen : (parsePens oldPenRule (klineNormalize ⟨.up⟩ sample79Bars)).length = 11 := by decide +kernel
  refine ⟨hlen, by decide +kernel, h1.1, h2.2.1, h2.2.2.2.2,
    h3 20 (by simp [hlen]), h4,
    segmentTrace_eq_nil_of_le .main _ 11 (by omega),
    segmentTrace_eq_nil_of_le .main _ 12 (by omega),
    segmentBase_eq_nil_of_le ⟨.up⟩ oldPenRule 11 .main sample79Bars (by omega)⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
/-- 非空真见证 2：在第 81 课图二 g（`rawBarsRat (toRatList v81_2g)`）上，在 `⟨.up⟩`、`oldPenRule`
与默认取早下经 `parsePens` 产出 9 笔，主干 `segmentTrace .main` 产出第二种确认（`[0, 3)`）、
无缺口确认（`[3, 6)`）与开放末段（`[6, 9)`），同时验证全行原切片有效、相邻连接与方向交替、
`segmentBase` 全记录等式、燃料 `15` 的等式、九笔的两条已确认段在十一笔延长表中仍是完整记录前缀，
以及 `start = 9` 返回空。 -/
theorem witness_lesson81_2g_four_properties_and_oob :
    let bars := rawBarsRat (toRatList v81_2g)
    let ps := parsePens oldPenRule (klineNormalize ⟨.up⟩ bars)
    let ss := segmentTrace .main ps 0
    let psLong := pensOfRat (toRatList (v81_2g ++ [1, 8]))
    ps.length = 9 ∧
    psLong.length = 11 ∧
    projSegs ss = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] ∧
    RawValidAll ps (modelRunRows ps 0) ∧
    ss.IsChain (fun s₁ s₂ => s₁.firstPen + 3 + s₁.more.length = s₂.firstPen ∧ s₁.a.dir ≠ s₂.a.dir) ∧
    ((segmentBase ⟨.up⟩ oldPenRule 0 .main).build bars).seq.items = ss.map Segment.toSeg ∧
    segmentTrace.walkMain ps (0 + ·) (ps.drop 0) 15 = ss ∧
    psLong.take 9 = ps ∧
    (ss.filter fun s => s.endedBy.isSome).length = 2 ∧
    ((ss.filter fun s => s.endedBy.isSome) <+:
      ((segmentTrace .main psLong 0).filter fun s => s.endedBy.isSome)) ∧
    (segmentBase ⟨.up⟩ oldPenRule 9 .main).build bars = ⟨⟨[], .nil⟩⟩ := by
  let bars := rawBarsRat (toRatList v81_2g)
  let barsLong := rawBarsRat (toRatList (v81_2g ++ [1, 8]))
  have h1 := pipeline_main_rawValid_and_extrema ⟨.up⟩ oldPenRule bars 0 .preferEarlier
  have h2 := pipeline_main_wellformed_and_m4_exact ⟨.up⟩ oldPenRule bars 0
  have h3 := pipeline_main_deterministic ⟨.up⟩ oldPenRule bars 0 .preferEarlier
  have h4 := pipeline_main_confirmed_stable_pen_prefix ⟨.up⟩ oldPenRule barsLong 9 0 .preferEarlier
  have hlen : (parsePens oldPenRule (klineNormalize ⟨.up⟩ bars)).length = 9 := by decide +kernel
  have hlenLong : (pensOfRat (toRatList (v81_2g ++ [1, 8]))).length = 11 := by decide +kernel
  have hpref : (pensOfRat (toRatList (v81_2g ++ [1, 8]))).take 9 =
      parsePens oldPenRule (klineNormalize ⟨.up⟩ bars) := by decide +kernel
  have hc2 : ((segmentTrace .main (parsePens oldPenRule (klineNormalize ⟨.up⟩ bars)) 0).filter
      fun s => s.endedBy.isSome).length = 2 := by decide +kernel
  refine ⟨hlen, hlenLong, by decide +kernel, h1.1, h2.2.1, h2.2.2.2.2,
    h3 15 (by simp [hlen]), hpref, hc2,
    by dsimp only [pensOfRat, barsLong] at h4 hpref ⊢; rw [hpref] at h4; exact h4,
    segmentBase_eq_nil_of_le ⟨.up⟩ oldPenRule 9 .main bars (by omega)⟩

end ChanTest.SegLandWitnesses
