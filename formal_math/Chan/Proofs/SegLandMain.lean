module

public import Chan.Proofs.SegLandStability
public import Chan.Proofs.RealEndpoints

/-!
# 主干线段主配置公开定理：身份桥、起点越界、四项一般定理、方向交替与全记录等式（#2517）

本模块将 `Chan.Proofs.SegLandModel`、`Chan.Proofs.SegLandBase` 与 `Chan.Proofs.SegLandStability` 的结果
直接落到主干 `Chan.Defs.Base.segmentTrace`、`Chan.Defs.Base.segmentTrace.walkMain` 与
`Chan.Defs.Base.parseSegments` 上，保持价格载体宇宙多态（`P : Type u`、`[LinearOrder P]`）：

1. 身份桥：主干 `segmentTrace .main pens start` 与证明模型 `modelSegmentTrace pens start` 无前提逐项相等
   （`segmentTrace_main_eq_modelSegmentTrace`）；主干 `segmentTrace.walkMain` 与 `modelWalk` 的
   `filterMap (rawSegmentOfRow orig)` 无前提逐项相等。
2. 起点越界：`pens.length ≤ start` 时，主干 `segmentTrace cfg pens start` 与 `parseSegments cfg pens start`
   对任意 `SegRuleConfig`（涵盖四种配置）返回空，由此消去四项一般定理中的起点上界前提。
3. 四项一般定理（直接陈述在 `Chan.Defs.Base.segmentTrace .main` 上，任意起点）：
   - 原始切片有效与包络极值（`segmentTrace_main_rawValid`、`segmentTrace_main_toSeg_extrema`）：
     前提为 `pens.IsChain penLinks` 与 `∀ d', penGeometry d' pens`；
   - 完整良构（`segmentTrace_main_wellformed`）：同上前提；
   - 燃料无关确定性（`segmentTrace_main_deterministic`）：无需笔表前提，要求 `fuel ≥ (pens.drop start).length`；
   - 延拓稳定（`segmentTrace_main_confirmed_stable_append`、`segmentTrace_main_confirmed_stable_take`）：
     前提要求于延长后的整条笔表，比较的是已确认段前缀。
4. 相邻段方向交替与全记录等式：
   - 主配置：在 `penLinks` 与 `penGeometry` 前提下相邻起笔方向交替（`segmentTrace_main_alternates`），
     结合 `Chan.Proofs.RealEndpoints.parseSegments_go_eq_of_alternating` 得到 `parseSegments .main`
     各项逐项等于 `(segmentTrace .main pens start).map Segment.toSeg`（`parseSegments_main_eq_map_toSeg`）；
   - 非主三种配置（`cfg ≠ .main`）：无前提方向交替（`segmentTrace_nonmain_alternates`）、无前提全记录等式
     （`parseSegments_nonmain_eq_map_toSeg`）以及与不含 `.main` 分支的非主对照路径的逐点等式；
   - 无前提时对任意配置的端价、包络、来源逐项保持，由 `Chan.Proofs.RealEndpoints.parseSegments_go_preserves_fields`
     直接给出（`parseSegments_preserves_fields`）。
-/

@[expose] public section

namespace Chan.Proofs.SegLand

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open Chan.Proofs.PenBridge
open Chan.Proofs.RealEndpoints

universe u
variable {P : Type u} [LinearOrder P]

/-! ## 一、身份桥：主干 `segmentTrace .main` 与证明模型 `modelSegmentTrace` 无前提逐项相等 -/

private def winKey (w : WorkWin P) : Nat × SegTermKind × Nat × Pen P × Nat :=
  (w.size, w.row.seg.endedBy.getD .noGap, w.row.confirmIdx.getD 0, w.cut.head, w.cut.extra)

private theorem findSome?_map_comm {α β γ : Type _} (f : α → Option β) (g : β → γ) (l : List α) :
    l.findSome? (fun x => (f x).map g) = (l.findSome? f).map g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.findSome?_cons]
    cases f a with
    | none => exact ih
    | some b => rfl

private theorem atTimeMain_eq_map_modelAtTime (ps : List (Pen P)) :
    atTimeMain ps = (modelAtTime 0 0 ps).map winKey := by
  unfold atTimeMain modelAtTime
  cases ps with
  | nil => rfl
  | cons a rest =>
    dsimp only
    rw [← findSome?_map_comm]
    congr 1
    funext n
    cases segmentBreak .main a.dir ((a :: rest).take n) ((a :: rest).drop n) with
    | none => rfl
    | some r =>
      dsimp only
      cases hs : segmentOfPens 0 (some r) ((a :: rest).take n) with
      | none => rfl
      | some s =>
        have hend : s.endedBy = some r := segmentOfPens_endedBy 0 (some r) _ s hs
        cases (a :: rest).drop n with
        | nil => rfl
        | cons f tl =>
          dsimp only
          by_cases hr : r = .noGap
          · rw [ite_eq_left hr, ite_eq_left hr]
            unfold modelCutAt
            dsimp only
            by_cases hj : markFirstAbsorb a.dir f.start.pivot.extreme f.stop.pivot.extreme
                f.stop.pivot.extreme 1 0 (tl.take tl.length) = 0
            · rw [ite_eq_left hj, ite_eq_left hj]
              dsimp only [Option.map, winKey]; rw [hend]; rfl
            · rw [ite_eq_right hj, ite_eq_right hj]
              cases (f :: tl)[markFirstAbsorb a.dir f.start.pivot.extreme f.stop.pivot.extreme
                  f.stop.pivot.extreme 1 0 (tl.take tl.length)]? with
              | none => rfl
              | some p =>
                dsimp only
                cases splicePen? f p with
                | none => rfl
                | some g => dsimp only [Option.map, winKey]; rw [hend]; rfl
          · rw [ite_eq_right hr, ite_eq_right hr]
            dsimp only [Option.map, winKey]; rw [hend]; rfl

private theorem winnerMain_eq_map_modelWinner (ps : List (Pen P)) :
    ps.inits.findSome? atTimeMain = (modelWinner 0 0 ps).map winKey := by
  unfold modelWinner
  have hfun : (atTimeMain : List (Pen P) → _) = fun x => (modelAtTime 0 0 x).map winKey :=
    funext atTimeMain_eq_map_modelAtTime
  rw [hfun]
  exact findSome?_map_comm _ _ _

private theorem openRow_endVertex_eq (ps : List (Pen P)) :
    ((sizes ps.length).reverse.findSome? fun n =>
      match segmentOfPens 0 none (ps.take n) with
      | some _ => some n
      | none => none) =
    (openRow 0 0 ps).map (fun r => r.endVertex) := by
  unfold openRow
  generalize (sizes ps.length).reverse = ls
  induction ls with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.findSome?_cons]
    cases segmentOfPens 0 none (ps.take n) with
    | none => simpa using ih
    | some s => simp

private theorem openRow_endedBy_none {ps : List (Pen P)} {r : WorkRow P}
    (h : openRow 0 0 ps = some r) : r.seg.endedBy = none := by
  unfold openRow at h
  obtain ⟨n, _, hn⟩ := List.exists_of_findSome?_eq_some h
  cases hs : segmentOfPens 0 none (ps.take n) with
  | none => simp [hs] at hn
  | some s =>
    rw [hs] at hn
    simp only [Option.map_some, Option.some.injEq] at hn
    subst hn
    exact segmentOfPens_endedBy 0 none _ s hs

private theorem modelWinner_row_fields {ps : List (Pen P)} {w : WorkWin P}
    (h : modelWinner 0 0 ps = some w) :
    w.row.endVertex = w.size ∧ w.row.seg.endedBy.isSome = true ∧ w.row.confirmIdx.isSome = true := by
  obtain ⟨_, _, _, _, hev, _, _, _, _, _, _, r, k, _, _, _, _, _, _, _, hend, hci, _⟩ :=
    modelWinner_base_props ps w h
  exact ⟨hev, by simp [hend], by simp [hci]⟩

/-- 身份桥（递归循环层）：主干 `segmentTrace.walkMain` 与证明模型 `modelWalk` 经 `rawSegmentOfRow`
过滤重建后的输出逐项相等，对任意原笔表、坐标映射、工作余列与燃料无前提成立。 -/
theorem segmentTrace_walkMain_eq_filterMap_modelWalk (orig : List (Pen P)) :
    ∀ (fuel : Nat) (pos : Nat → Nat) (rest : List (Pen P)),
      segmentTrace.walkMain orig pos rest fuel =
        (modelWalk pos rest fuel).filterMap (rawSegmentOfRow orig)
  | 0, _, _ => rfl
  | fuel + 1, pos, rest => by
    unfold segmentTrace.walkMain
    simp only [modelWalk]
    rw [winnerMain_eq_map_modelWinner]
    cases hw : modelWinner 0 0 rest with
    | none =>
      dsimp only
      change (match (sizes rest.length).reverse.findSome? (fun n =>
          match segmentOfPens 0 none (rest.take n) with
          | some _ => some n
          | none => none) with
        | none => ([] : List (Segment P))
        | some n =>
          match segmentOfPens (pos 0) none ((orig.drop (pos 0)).take (pos n - pos 0)) with
          | some s => [s]
          | none => []) = _
      rw [openRow_endVertex_eq]
      cases ho : openRow 0 0 rest with
      | none => rfl
      | some r =>
        have hend := openRow_endedBy_none ho
        simp only [Option.map_some, Option.toList_some, List.map_cons, List.map_nil,
          List.filterMap_cons, List.filterMap_nil]
        unfold rawSegmentOfRow rawSlice
        simp only [rowAt, hend]
        cases segmentOfPens (pos 0) none ((orig.drop (pos 0)).take (pos r.endVertex - pos 0)) <;> rfl
    | some w =>
      obtain ⟨hev, hend_some, _⟩ := modelWinner_row_fields hw
      obtain ⟨rk, hrk⟩ := Option.isSome_iff_exists.mp hend_some
      simp only [Option.map_some, winKey, hrk, Option.getD_some]
      have hred_eq :
          (if rk = .noGap then editConfirmOnce (w.row.confirmIdx.getD 0 - w.cut.extra)
              (w.cut.head :: (rest.drop (w.size + 1)).drop w.cut.extra)
           else (w.cut.head :: (rest.drop (w.size + 1)).drop w.cut.extra, 0)) =
          modelReduceB1 w.cut (some rk) (w.row.confirmIdx.getD 0) (rest.drop (w.size + 1)) := by
        unfold modelReduceB1
        change (if rk = .noGap then editConfirmOnce (w.row.confirmIdx.getD 0 - w.cut.extra)
              (w.cut.apply (rest.drop (w.size + 1)))
           else (w.cut.apply (rest.drop (w.size + 1)), 0)) =
          (if some rk = some .noGap then editConfirmOnce (w.row.confirmIdx.getD 0 - w.cut.extra)
              (w.cut.apply (rest.drop (w.size + 1)))
           else (w.cut.apply (rest.drop (w.size + 1)), 0))
        by_cases hng : rk = .noGap
        · subst hng; simp
        · have hne : some rk ≠ some SegTermKind.noGap := fun h => hng (Option.some.inj h)
          rw [ite_eq_right hng, ite_eq_right hne]
      rw [hred_eq]
      have hpos_eq :
          (fun v => pos (w.size + v + (if 0 < v then w.cut.extra else 0) +
            (if w.row.confirmIdx.getD 0 - w.cut.extra < v then
              (modelReduceB1 w.cut (some rk) (w.row.confirmIdx.getD 0) (rest.drop (w.size + 1))).2
            else 0))) =
          shift pos w.size w.cut.extra (w.row.confirmIdx.getD 0 - w.cut.extra)
            (modelReduceB1 w.cut (some rk) (w.row.confirmIdx.getD 0) (rest.drop (w.size + 1))).2 := rfl
      rw [hpos_eq, segmentTrace_walkMain_eq_filterMap_modelWalk orig fuel]
      simp only [List.filterMap_cons]
      unfold rawSegmentOfRow rawSlice
      simp only [rowAt, hrk, hev]
      cases segmentOfPens (pos 0) (some rk) ((orig.drop (pos 0)).take (pos w.size - pos 0)) <;> rfl

/-- 身份桥主定理：主干 `Chan.Defs.Base.segmentTrace .main pens start` 与证明模型轨迹
`modelSegmentTrace pens start` 对任意宇宙、任意笔表与任意起点逐项相等，无任何前提。 -/
theorem segmentTrace_main_eq_modelSegmentTrace (pens : List (Pen P)) (start : Nat) :
    segmentTrace .main pens start = modelSegmentTrace pens start := by
  unfold segmentTrace modelSegmentTrace modelRowTrace
  simp only [ite_true]
  exact segmentTrace_walkMain_eq_filterMap_modelWalk pens _ _ _

/-! ## 二、起点越界行为（四种配置与证明模型） -/

/-- 主干 `segmentTrace.walkMain` 在空余列上对任意燃料均返回空列。 -/
theorem segmentTrace_walkMain_nil (orig : List (Pen P)) (pos : Nat → Nat) (fuel : Nat) :
    segmentTrace.walkMain orig pos [] fuel = [] := by
  cases fuel with
  | zero => rfl
  | succ f =>
    simp [segmentTrace.walkMain, atTimeMain]

/-- 主干 `segmentTrace` 在 `pens.length ≤ start`（含相等与严格越界）时对任意配置均返回空列。 -/
theorem segmentTrace_eq_nil_of_le (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat)
    (hle : pens.length ≤ start) :
    segmentTrace cfg pens start = [] := by
  have hdrop : pens.drop start = [] := List.drop_eq_nil_iff.mpr hle
  unfold segmentTrace
  split_ifs
  · simp [hdrop, segmentTrace.walkMain]
  · simp [hdrop, segmentTrace.walk]

/-- 主干 `segmentTrace .main` 在 `pens.length < start` 时返回空列。 -/
theorem segmentTrace_main_eq_nil_of_gt (pens : List (Pen P)) (start : Nat)
    (hgt : pens.length < start) :
    segmentTrace .main pens start = [] :=
  segmentTrace_eq_nil_of_le .main pens start (Nat.le_of_lt hgt)

/-- 主干 `parseSegments` 在 `pens.length ≤ start` 时对任意配置均返回空交替列。 -/
theorem parseSegments_eq_nil_of_le (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat)
    (hle : pens.length ≤ start) :
    parseSegments cfg pens start = ⟨[], .nil⟩ := by
  unfold parseSegments
  rw [segmentTrace_eq_nil_of_le cfg pens start hle]
  rfl

/-- 默认起点 `0` 对任意笔表满足 `0 ≤ pens.length`。 -/
theorem default_start_le (pens : List (Pen P)) : 0 ≤ pens.length :=
  Nat.zero_le _

/-- 证明模型 `modelRowTrace` 在 `pens.length ≤ start` 时返回空列。 -/
theorem modelRowTrace_eq_nil_of_le (pens : List (Pen P)) (start : Nat)
    (hle : pens.length ≤ start) :
    modelRowTrace pens start = [] := by
  have hdrop : pens.drop start = [] := List.drop_eq_nil_iff.mpr hle
  unfold modelRowTrace
  simp [hdrop, modelWalk]

/-- 证明模型 `modelRunRows` 在 `pens.length ≤ start` 时返回空列。 -/
theorem modelRunRows_eq_nil_of_le (pens : List (Pen P)) (start : Nat)
    (hle : pens.length ≤ start) :
    modelRunRows pens start = [] := by
  unfold modelRunRows
  rw [modelRowTrace_eq_nil_of_le pens start hle]
  rfl

/-- 证明模型工作行原始切片有效（任意起点，前提为 `penLinks` 与双向 `penGeometry`）。 -/
theorem modelRowTrace_rawValidAll_any_start (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain penLinks) (hg : ∀ d', penGeometry d' pens) :
    RawValidAll pens (modelRunRows pens start) := by
  by_cases hs : start ≤ pens.length
  · exact modelRowTrace_rawValidAll pens start ch hg hs
  · rw [modelRunRows_eq_nil_of_le pens start (by omega)]
    intro r hr; simp at hr

/-- 证明模型工作行完整良构（任意起点，前提为 `penLinks` 与双向 `penGeometry`）。 -/
theorem modelRowTrace_wellformed_any_start (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain penLinks) (hg : ∀ d', penGeometry d' pens) :
    let rs := modelRowTrace pens start
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      start ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧
      (r.endVertex - r.seg.firstPen) % 2 = 1 ∧ r.endVertex ≤ pens.length) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen ∧ r₁.seg.a.dir ≠ r₂.seg.a.dir) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = start) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome) := by
  by_cases hs : start ≤ pens.length
  · exact modelRowTrace_wellformed pens start ch hg hs
  · have hnil := modelRowTrace_eq_nil_of_le pens start (by omega)
    simp [hnil]

/-! ## 三、主干 `segmentTrace .main` 的四项一般定理（任意起点） -/

private def rowProj (r : WorkRow P) : SegRow :=
  (r.seg.firstPen, r.endVertex, r.seg.endedBy)

private theorem row_rawValid_of_all (pens : List (Pen P)) (rs : List (WorkRow P))
    (h : RawValidAll pens (projRows rs)) :
    ∀ r ∈ rs, RawSegValid pens (rowProj r) :=
  fun r hr => h (rowProj r) (List.mem_map_of_mem hr)

/-- 单条有效工作行从原笔列经 `segmentOfPens` 重建 `Segment P` 的精确字段规约。 -/
theorem rawSegmentOfRow_of_valid (pens : List (Pen P)) (r : WorkRow P)
    (hv : RawSegValid pens (r.seg.firstPen, r.endVertex, r.seg.endedBy)) :
    ∃ s : Segment P,
      rawSegmentOfRow pens r = some s ∧
      s.firstPen = r.seg.firstPen ∧
      s.firstPen + 3 + s.more.length = r.endVertex ∧
      s.endedBy = r.seg.endedBy ∧
      s.a :: s.b :: s.c :: s.more = rawSlice pens r.seg.firstPen r.endVertex ∧
      s.penSpan.first = r.seg.firstPen ∧
      s.penSpan.last + 1 = r.endVertex := by
  obtain ⟨hlt, hle, hsome⟩ := hv
  dsimp only at hlt hle hsome
  obtain ⟨s, hseg⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hslice, hfp, hend⟩ := segmentOfPens_spec hseg
  have hlen_slice : (rawSlice pens r.seg.firstPen r.endVertex).length = r.endVertex - r.seg.firstPen := by
    simp [rawSlice, List.length_take, List.length_drop]; omega
  have hlen_s : 3 + s.more.length = r.endVertex - r.seg.firstPen := by
    have h1 := congrArg List.length hslice
    simp only [List.length_cons] at h1; omega
  refine ⟨s, hseg, hfp, by omega, hend, hslice.symm, ?_, ?_⟩
  · simp [Segment.penSpan, hfp]
  · simp [Segment.penSpan, hfp]; omega

private theorem filterMap_proj_eq (pens : List (Pen P)) (rs : List (WorkRow P))
    (hall : ∀ r ∈ rs, RawSegValid pens (rowProj r)) :
    projSegs (rs.filterMap (rawSegmentOfRow pens)) = projRows rs ∧
    (rs.filterMap (rawSegmentOfRow pens)).length = rs.length ∧
    (∀ s ∈ rs.filterMap (rawSegmentOfRow pens),
      ∃ r ∈ rs, rawSegmentOfRow pens r = some s) := by
  induction rs with
  | nil => simp [projSegs, projRows]
  | cons r rs ih =>
    have hvr : RawSegValid pens (rowProj r) := hall r (by simp)
    have hrest : ∀ x ∈ rs, RawSegValid pens (rowProj x) := fun x hx => hall x (List.mem_cons_of_mem _ hx)
    obtain ⟨s, hs, hfp, hendV, hend, _, _, _⟩ := rawSegmentOfRow_of_valid pens r hvr
    obtain ⟨hproj, hlen, hmem⟩ := ih hrest
    simp only [List.filterMap_cons, hs, projSegs, projRows, List.map_cons, List.length_cons]
    refine ⟨?_, by omega, ?_⟩
    · exact congrArg₂ List.cons (by rw [hendV, hfp, hend]) hproj
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨r, by simp, hs⟩
      · obtain ⟨r', hr', hsr'⟩ := hmem x hx'
        exact ⟨r', List.mem_cons_of_mem _ hr', hsr'⟩

/-- 零丢行与切点对齐定理：在共端链与双向几何前提下，主干 `segmentTrace .main pens start` 的切点与终结摘要
逐项等于证明模型 `modelRunRows pens start`（任意起点）。 -/
theorem segmentTrace_main_proj_eq (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain penLinks) (hg : ∀ d', penGeometry d' pens) :
    projSegs (segmentTrace .main pens start) = modelRunRows pens start := by
  rw [segmentTrace_main_eq_modelSegmentTrace]
  exact (filterMap_proj_eq pens (modelRowTrace pens start)
    (row_rawValid_of_all pens _ (modelRowTrace_rawValidAll_any_start pens start ch hg))).1

/-- 段数相等定理：在共端链与双向几何前提下，主干 `segmentTrace .main pens start` 与证明模型工作行列表长度相等（任意起点）。 -/
theorem segmentTrace_main_length_eq (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain penLinks) (hg : ∀ d', penGeometry d' pens) :
    (segmentTrace .main pens start).length = (modelRowTrace pens start).length := by
  rw [segmentTrace_main_eq_modelSegmentTrace]
  exact (filterMap_proj_eq pens (modelRowTrace pens start)
    (row_rawValid_of_all pens _ (modelRowTrace_rawValidAll_any_start pens start ch hg))).2.1

/-- **一般定理 1a（原始切片有效与段字段）**：在共端链 `pens.IsChain penLinks` 与双向几何
`∀ d', penGeometry d' pens` 前提下，对任意起点 `start`，主干 `segmentTrace .main pens start` 输出的每一段
（含已确认段与未完成尾段）的笔列恰好是原笔表上的连续切片，该切片可由 `segmentOfPens` 重建并满足 `RawSegValid`，
且所列字段与结构约束均成立。 -/
theorem segmentTrace_main_rawValid (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain penLinks) (hg : ∀ d', penGeometry d' pens) :
    ∀ s ∈ segmentTrace .main pens start,
      let slice := rawSlice pens s.firstPen (s.firstPen + 3 + s.more.length)
      s.a :: s.b :: s.c :: s.more = slice ∧
      segmentOfPens s.firstPen s.endedBy slice = some s ∧
      RawSegValid pens (s.firstPen, s.firstPen + 3 + s.more.length, s.endedBy) ∧
      s.firstPen + 3 + s.more.length ≤ pens.length ∧
      s.penSpan.first = s.firstPen ∧
      s.penSpan.last = s.firstPen + 2 + s.more.length ∧
      overlapsList s.a.range [s.b.range, s.c.range] ∧
      s.more.length % 2 = 0 ∧
      slice.IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) ∧
      advances s.a.dir s.a.start.pivot.extreme ((s.c :: s.more).getLast (by simp)).stop.pivot.extreme = true := by
  rw [segmentTrace_main_eq_modelSegmentTrace]
  have hall := row_rawValid_of_all pens _ (modelRowTrace_rawValidAll_any_start pens start ch hg)
  have hmem := (filterMap_proj_eq pens (modelRowTrace pens start) hall).2.2
  intro s hsmem
  obtain ⟨r, hr, hsr⟩ := hmem s hsmem
  have hvr := hall r hr
  obtain ⟨s', hs', hfp, hendV, hend, hslice, _, _⟩ := rawSegmentOfRow_of_valid pens r hvr
  have hss' : s' = s := Option.some.inj (hs'.symm.trans hsr)
  subst hss'
  have hslice_eq : s'.a :: s'.b :: s'.c :: s'.more = rawSlice pens s'.firstPen (s'.firstPen + 3 + s'.more.length) := by
    rw [hendV, hfp]; exact hslice
  have hrebuilt : segmentOfPens s'.firstPen s'.endedBy (rawSlice pens s'.firstPen (s'.firstPen + 3 + s'.more.length)) = some s' := by
    unfold rawSegmentOfRow at hs'
    rwa [hendV, hfp, hend]
  have hraw : RawSegValid pens (s'.firstPen, s'.firstPen + 3 + s'.more.length, s'.endedBy) := by
    have h1 := hvr
    dsimp [rowProj] at h1
    rwa [hendV, hfp, hend]
  have hle : s'.firstPen + 3 + s'.more.length ≤ pens.length := by
    have := hvr.2.1; dsimp [rowProj] at this; omega
  exact ⟨hslice_eq, hrebuilt, hraw, hle, rfl, rfl, s'.common, s'.evenTail, hslice_eq ▸ s'.chain, s'.forward⟩

/-- **一般定理 1b（包络与真实极值保真）**：在共端链 `pens.IsChain penLinks` 与双向几何
`∀ d', penGeometry d' pens` 前提下，对任意起点 `start`，主干 `segmentTrace .main pens start` 输出的每一段
经 `Segment.toSeg` 投影所得的包络区间与来源跨度等于对应原笔切片的 `hullOfPens`，
其低端是该原笔切片各笔低价的下界且在切片内某笔取得，高端是各笔高价的上界且在切片内某笔取得。 -/
theorem segmentTrace_main_toSeg_extrema (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain penLinks) (hg : ∀ d', penGeometry d' pens) :
    ∀ s ∈ segmentTrace .main pens start,
      let slice := rawSlice pens s.firstPen (s.firstPen + 3 + s.more.length)
      hullOfPens slice = some (s.toSeg.range, s.toSeg.source) ∧
      (∀ p ∈ slice, s.toSeg.range.lo ≤ p.range.lo) ∧
      (∃ p ∈ slice, p.range.lo = s.toSeg.range.lo) ∧
      (∀ p ∈ slice, p.range.hi ≤ s.toSeg.range.hi) ∧
      (∃ p ∈ slice, p.range.hi = s.toSeg.range.hi) := by
  have hfields := segmentTrace_main_rawValid pens start ch hg
  intro s hsmem
  obtain ⟨hslice_eq, _⟩ := hfields s hsmem
  have hhull : hullOfPens (rawSlice pens s.firstPen (s.firstPen + 3 + s.more.length)) =
      some (s.toSeg.range, s.toSeg.source) := by
    rw [← hslice_eq]; rfl
  exact ⟨hhull, hullOfPens_extrema hhull⟩

/-- **一般定理 2（完整良构）**：在共端链 `pens.IsChain penLinks` 与双向几何 `∀ d', penGeometry d' pens` 前提下，
对任意起点 `start`，主干 `segmentTrace .main pens start` 满足：首段起于 `start`；相邻段的原笔切片首尾相接且起笔方向相异；
各段原切片落于笔表界内；每一非末段均已确认。 -/
theorem segmentTrace_main_wellformed (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain penLinks) (hg : ∀ d', penGeometry d' pens) :
    let ss := segmentTrace .main pens start
    (∀ s ∈ ss.head?, s.firstPen = start) ∧
    ss.IsChain (fun s₁ s₂ => s₁.firstPen + 3 + s₁.more.length = s₂.firstPen ∧ s₁.a.dir ≠ s₂.a.dir) ∧
    (∀ s ∈ ss, s.firstPen + 3 + s.more.length ≤ pens.length) ∧
    (∀ s ∈ ss.dropLast, s.endedBy.isSome = true) := by
  have hfields := segmentTrace_main_rawValid pens start ch hg
  have hall := row_rawValid_of_all pens _ (modelRowTrace_rawValidAll_any_start pens start ch hg)
  have hwf := modelRowTrace_wellformed_any_start pens start ch hg
  have haux : ∀ (rs : List (WorkRow P)),
      (∀ r ∈ rs, RawSegValid pens (rowProj r)) →
      rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen ∧ r₁.seg.a.dir ≠ r₂.seg.a.dir) →
      (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome) →
      let ss := rs.filterMap (rawSegmentOfRow pens)
      (∀ s ∈ ss.head?, ∃ r ∈ rs.head?, s.firstPen = r.seg.firstPen) ∧
      ss.IsChain (fun s₁ s₂ => s₁.firstPen + 3 + s₁.more.length = s₂.firstPen ∧ s₁.a.dir ≠ s₂.a.dir) ∧
      (∀ s ∈ ss.dropLast, s.endedBy.isSome) := by
    intro rs hrall hrch hrdl
    induction rs with
    | nil => simp
    | cons r rs ih =>
      obtain ⟨s, hs_eq, hfp, hendV, hend, hslice, _, _⟩ := rawSegmentOfRow_of_valid pens r (hrall r (by simp))
      have hrest_all : ∀ x ∈ rs, RawSegValid pens (rowProj x) := fun x hx => hrall x (List.mem_cons_of_mem _ hx)
      cases rs with
      | nil =>
        simp only [List.filterMap_cons, List.filterMap_nil, hs_eq]
        refine ⟨?_, List.isChain_singleton _, by simp⟩
        intro x hx; simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx; subst hx
        exact ⟨r, by simp, hfp⟩
      | cons r2 rs2 =>
        obtain ⟨⟨hconn, _⟩, hch2⟩ := List.isChain_cons_cons.mp hrch
        have hdl2 : ∀ x ∈ (r2 :: rs2).dropLast, x.seg.endedBy.isSome := fun x hx =>
          hrdl x (by simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), hx])
        obtain ⟨_, hss_ch, hss_dl⟩ := ih hrest_all hch2 hdl2
        obtain ⟨s2, hs2_eq, hfp2, _, _, hslice2, _, _⟩ := rawSegmentOfRow_of_valid pens r2 (hrest_all r2 (by simp))
        have hs_dir_ne : s.a.dir ≠ s2.a.dir := by
          have hlast_is_odd : s.a.dir = ((s.c :: s.more).getLast (by simp)).dir := by
            let rec hstep : ∀ (x y : Pen P) (zs : List (Pen P)),
                (x :: y :: zs).IsChain (fun u v => u.dir ≠ v.dir ∧ u.stop.pivot = v.start.pivot) →
                zs.length % 2 = 1 → x.dir = ((y :: zs).getLast (by simp)).dir
              | _, _, [], _, h => by simp at h
              | x, y, [z], hch', _ => by
                obtain ⟨hxy, hrest'⟩ := List.isChain_cons_cons.mp hch'
                obtain ⟨hyz, _⟩ := List.isChain_cons_cons.mp hrest'
                cases hx : x.dir <;> cases hy : y.dir <;> cases hz : z.dir <;>
                  simp [hx, hy, hz] at hxy hyz ⊢
              | x, y, z :: u :: us, hch', hodd => by
                obtain ⟨hxy, hrest'⟩ := List.isChain_cons_cons.mp hch'
                obtain ⟨hyz, hrest2⟩ := List.isChain_cons_cons.mp hrest'
                have hxz : x.dir = z.dir := by
                  cases hx : x.dir <;> cases hy : y.dir <;> cases hz : z.dir <;>
                    simp [hx, hy, hz] at hxy hyz ⊢
                have hrec := hstep z u us hrest2 (by simp at hodd ⊢; omega)
                simpa [hxz] using hrec
            have hlen_odd : (s.c :: s.more).length % 2 = 1 := by simp; have := s.evenTail; omega
            exact hstep s.a s.b (s.c :: s.more) s.chain hlen_odd
          have hvr_lt : r.seg.firstPen < r.endVertex := (hrall r (by simp)).1
          have hvr_le : r.endVertex ≤ pens.length := (hrall r (by simp)).2.1
          have hvr2_lt : r2.seg.firstPen < r2.endVertex := (hrest_all r2 (by simp)).1
          have hvr2_le : r2.endVertex ≤ pens.length := (hrest_all r2 (by simp)).2.1
          have hget_last : pens[r.endVertex - 1]? = some ((s.c :: s.more).getLast (by simp)) := by
            have hlen_s : (rawSlice pens r.seg.firstPen r.endVertex).length = r.endVertex - r.seg.firstPen := by
              simp [rawSlice, List.length_take, List.length_drop]; omega
            have hgl : (s.a :: s.b :: s.c :: s.more)[(s.a :: s.b :: s.c :: s.more).length - 1]? =
                some ((s.c :: s.more).getLast (by simp)) := by
              rw [List.getElem?_eq_getElem (by simp)]
              congr 1
              rw [← List.getLast_eq_getElem (by simp)]
              simp [List.getLast_cons]
            rw [hslice, hlen_s] at hgl
            simp only [rawSlice, List.getElem?_take, List.getElem?_drop] at hgl
            have hcond : r.endVertex - r.seg.firstPen - 1 < r.endVertex - r.seg.firstPen := by omega
            rw [ite_eq_left hcond] at hgl
            simpa [show r.seg.firstPen + (r.endVertex - r.seg.firstPen - 1) = r.endVertex - 1 by omega] using hgl
          have hget_next : pens[r.endVertex]? = some s2.a := by
            have h0 : (s2.a :: s2.b :: s2.c :: s2.more)[0]? = some s2.a := rfl
            rw [hslice2] at h0
            simp only [rawSlice, List.getElem?_take, List.getElem?_drop] at h0
            rw [ite_eq_left (by omega), Nat.add_zero, ← hconn] at h0
            exact h0
          have hpair := List.isChain_iff_getElem.mp ch (r.endVertex - 1) (by omega)
          have h1 : pens[r.endVertex - 1] = (s.c :: s.more).getLast (by simp) := by
            have := List.getElem?_eq_getElem (show r.endVertex - 1 < pens.length by omega)
            rw [hget_last] at this; exact Option.some.inj this.symm
          have h2 : pens[r.endVertex] = s2.a := by
            have := List.getElem?_eq_getElem (show r.endVertex < pens.length by omega)
            rw [hget_next] at this; exact Option.some.inj this.symm
          have hlink : penLinks ((s.c :: s.more).getLast (by simp)) s2.a := by
            have hidx : r.endVertex - 1 + 1 = r.endVertex := by omega
            rw [← h1, ← h2]; simpa [hidx] using hpair
          rw [hlast_is_odd]
          exact dir_next hlink
        simp only [List.filterMap_cons, hs_eq, hs2_eq] at hss_ch hss_dl ⊢
        refine ⟨?_, ?_, ?_⟩
        · intro x hx; simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx; subst hx
          exact ⟨r, by simp, hfp⟩
        · exact List.isChain_cons_cons.mpr ⟨⟨by omega, hs_dir_ne⟩, hss_ch⟩
        · intro x hx
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.mem_cons] at hx
          rcases hx with rfl | hx'
          · have hr_some : r.seg.endedBy.isSome :=
              hrdl r (by simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)])
            rwa [hend]
          · exact hss_dl x hx'
  obtain ⟨hhd, hch', hdl'⟩ := haux (modelRowTrace pens start) hall hwf.2.1 hwf.2.2.2
  refine ⟨?_, ?_, fun s hs' => (hfields s hs').2.2.2.1, ?_⟩
  · intro s hsmem
    rw [segmentTrace_main_eq_modelSegmentTrace] at hsmem
    obtain ⟨r, hr, hfp⟩ := hhd s hsmem
    rw [hfp]
    exact hwf.2.2.1 r hr
  · rw [segmentTrace_main_eq_modelSegmentTrace]
    exact hch'
  · intro s hsmem
    rw [segmentTrace_main_eq_modelSegmentTrace] at hsmem
    exact hdl' s hsmem

/-- **一般定理 3（燃料无关确定性）**：对任意笔表、任意起点与任意满足 `fuel ≥ (pens.drop start).length` 的燃料，
主干 `segmentTrace.walkMain` 与 `segmentTrace .main` 输出逐项相等，无需笔表共端或几何前提。 -/
theorem segmentTrace_main_deterministic (pens : List (Pen P)) (start : Nat) :
    ∀ fuel ≥ (pens.drop start).length,
      segmentTrace.walkMain pens (start + ·) (pens.drop start) fuel = segmentTrace .main pens start := by
  intro fuel hfuel
  rw [segmentTrace_walkMain_eq_filterMap_modelWalk, segmentTrace_main_eq_modelSegmentTrace]
  unfold modelSegmentTrace
  rw [modelRowTrace_deterministic pens start fuel hfuel]

private theorem modelWalk_confirmIdx_eq_endedBy (pos : Nat → Nat) (ps : List (Pen P)) (fuel : Nat) :
    ∀ r ∈ modelWalk pos ps fuel, r.confirmIdx.isSome = r.seg.endedBy.isSome := by
  induction fuel generalizing pos ps with
  | zero => intro r hr; simp [modelWalk] at hr
  | succ f ih =>
    intro r hr
    simp only [modelWalk] at hr
    cases hw : modelWinner 0 0 ps with
    | none =>
      rw [hw] at hr
      cases ho : openRow 0 0 ps with
      | none => rw [ho] at hr; simp at hr
      | some ro =>
        rw [ho] at hr
        simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at hr
        subst hr
        unfold openRow at ho
        obtain ⟨n, _, hn⟩ := List.exists_of_findSome?_eq_some ho
        cases hseg : segmentOfPens 0 none (ps.take n) with
        | none => simp [hseg] at hn
        | some s =>
          rw [hseg] at hn; simp only [Option.map_some, Option.some.injEq] at hn
          subst hn
          have hend := segmentOfPens_endedBy 0 none _ s hseg
          simp [rowAt, hend]
    | some w =>
      rw [hw] at hr
      rcases List.mem_cons.mp hr with rfl | hmem
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, r0, k0, _, _, _, _, _, _, _, hend, hci, _⟩ :=
          modelWinner_base_props ps w hw
        simp [rowAt, hend, hci]
      · exact ih _ _ r hmem

/-- **一般定理 4a（延拓稳定，末尾追加式）**：对任意起点 `start`，当延长后的整条笔表 `pens ++ extra`
满足共端链 `(pens ++ extra).IsChain penLinks` 与双向几何 `∀ d', penGeometry d' (pens ++ extra)` 时，
主干 `segmentTrace .main pens start` 中已确认的 `Segment` 列表保持为
`segmentTrace .main (pens ++ extra) start` 中已确认 `Segment` 列表的前缀。 -/
theorem segmentTrace_main_confirmed_stable_append (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain penLinks)
    (hg : ∀ d', penGeometry d' (pens ++ extra)) :
    ((segmentTrace .main pens start).filter fun s => s.endedBy.isSome) <+:
      ((segmentTrace .main (pens ++ extra) start).filter fun s => s.endedBy.isSome) := by
  by_cases hs : start ≤ pens.length
  · rw [segmentTrace_main_eq_modelSegmentTrace, segmentTrace_main_eq_modelSegmentTrace]
    have chP : pens.IsChain penLinks := (List.isChain_append.mp ch).1
    have hgP : ∀ d', penGeometry d' pens := fun d' q hq => hg d' q (List.mem_append_left _ hq)
    have hallP := row_rawValid_of_all pens _ (modelRowTrace_rawValidAll pens start chP hgP hs)
    have hallPE := row_rawValid_of_all (pens ++ extra) _
      (modelRowTrace_rawValidAll (pens ++ extra) start ch hg (by simp; omega))
    have hsyncP : ∀ r ∈ modelRowTrace pens start, r.confirmIdx.isSome = r.seg.endedBy.isSome :=
      modelWalk_confirmIdx_eq_endedBy _ _ _
    have hsyncPE : ∀ r ∈ modelRowTrace (pens ++ extra) start, r.confirmIdx.isSome = r.seg.endedBy.isSome :=
      modelWalk_confirmIdx_eq_endedBy _ _ _
    have hpref := modelRowTrace_stable_append pens extra start ch hg
    have hfilter_comm : ∀ (ps : List (Pen P)) (rs : List (WorkRow P)),
        (∀ r ∈ rs, RawSegValid ps (rowProj r)) →
        (∀ r ∈ rs, r.confirmIdx.isSome = r.seg.endedBy.isSome) →
        (rs.filterMap (rawSegmentOfRow ps)).filter (fun s => s.endedBy.isSome) =
          (confirmedRows rs).filterMap (rawSegmentOfRow ps) := by
      intro ps rs hall hsync
      induction rs with
      | nil => simp [confirmedRows]
      | cons r rs ih =>
        obtain ⟨s, hs_eq, _, _, hend, _, _, _⟩ := rawSegmentOfRow_of_valid ps r (hall r (by simp))
        have hsr := hsync r (by simp)
        have hrest := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
          (fun x hx => hsync x (List.mem_cons_of_mem _ hx))
        simp only [List.filterMap_cons, hs_eq, confirmedRows, List.filter_cons, hend, hsr]
        cases h : r.seg.endedBy.isSome
        · simp [confirmedRows, hrest]
        · simp [confirmedRows, hs_eq, hrest]
    rw [modelSegmentTrace, modelSegmentTrace, hfilter_comm pens _ hallP hsyncP,
      hfilter_comm (pens ++ extra) _ hallPE hsyncPE]
    have hraw_eq : ∀ r ∈ confirmedRows (modelRowTrace pens start),
        rawSegmentOfRow (pens ++ extra) r = rawSegmentOfRow pens r := by
      intro r hr
      have hmem : r ∈ modelRowTrace pens start := (List.mem_filter.mp hr).1
      have hvr := hallP r hmem
      unfold rawSegmentOfRow rawSlice
      have hle1 : r.seg.firstPen ≤ pens.length := by
        have := hvr.1; have := hvr.2.1; dsimp [rowProj] at *; omega
      have hle2 : r.endVertex - r.seg.firstPen ≤ (pens.drop r.seg.firstPen).length := by
        simp only [List.length_drop]; have := hvr.2.1; dsimp [rowProj] at *; omega
      rw [List.drop_append_of_le_length hle1, List.take_append_of_le_length hle2]
    obtain ⟨z, hz⟩ := hpref
    rw [← hz, List.filterMap_append]
    have heq_map : (confirmedRows (modelRowTrace pens start)).filterMap (rawSegmentOfRow (pens ++ extra)) =
        (confirmedRows (modelRowTrace pens start)).filterMap (rawSegmentOfRow pens) := by
      apply List.filterMap_congr
      intro r hr
      exact hraw_eq r hr
    rw [heq_map]
    exact List.prefix_append _ _
  · rw [segmentTrace_eq_nil_of_le .main pens start (by omega)]
    exact List.nil_prefix

/-- **一般定理 4b（延拓稳定，前缀截断式）**：在整条笔表 `pens` 满足 `penLinks` 与双向 `penGeometry` 前提下，
对任意截断长度 `k` 与任意起点 `start`，主干 `segmentTrace .main (pens.take k) start` 的已确认段保持为
`segmentTrace .main pens start` 已确认段的前缀。 -/
theorem segmentTrace_main_confirmed_stable_take (pens : List (Pen P)) (k start : Nat)
    (ch : pens.IsChain penLinks)
    (hg : ∀ d', penGeometry d' pens) :
    ((segmentTrace .main (pens.take k) start).filter fun s => s.endedBy.isSome) <+:
      ((segmentTrace .main pens start).filter fun s => s.endedBy.isSome) := by
  have ch' : (pens.take k ++ pens.drop k).IsChain penLinks := by
    rwa [List.take_append_drop]
  have hg' : ∀ d', penGeometry d' (pens.take k ++ pens.drop k) := by
    rwa [List.take_append_drop]
  have h := segmentTrace_main_confirmed_stable_append (pens.take k) (pens.drop k) start ch' hg'
  simpa [List.take_append_drop] using h

/-! ## 四、相邻段方向交替与全记录等式（主配置与另三种非主配置） -/

/-- 主配置相邻段起笔方向交替：在 `pens.IsChain penLinks` 与 `∀ d', penGeometry d' pens` 前提下，
对任意起点 `start`，`segmentTrace .main pens start` 输出相邻段起笔方向相异。 -/
theorem segmentTrace_main_alternates (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain penLinks) (hg : ∀ d', penGeometry d' pens) :
    (segmentTrace .main pens start).IsChain (fun s₁ s₂ => s₁.a.dir ≠ s₂.a.dir) :=
  (segmentTrace_main_wellformed pens start ch hg).2.1.imp fun {_ _} h => h.2

/-- 主配置 `parseSegments` 全记录等式：在 `pens.IsChain penLinks` 与 `∀ d', penGeometry d' pens` 前提下，
对任意起点 `start`，`parseSegments .main pens start` 的各项逐项等于 `(segmentTrace .main pens start).map Segment.toSeg`
（包含起笔方向、实际包络、来源跨度以及真实入口价与出口价）。 -/
theorem parseSegments_main_eq_map_toSeg (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain penLinks) (hg : ∀ d', penGeometry d' pens) :
    (parseSegments .main pens start).items = (segmentTrace .main pens start).map Segment.toSeg := by
  unfold parseSegments
  have halt : ((segmentTrace .main pens start).map Segment.toSeg).IsChain (fun x y => x.dir ≠ y.dir) :=
    List.isChain_map_of_isChain Segment.toSeg (fun _ _ h => h)
      (segmentTrace_main_alternates pens start ch hg)
  cases hm : (segmentTrace .main pens start).map Segment.toSeg with
  | nil => rfl
  | cons s ss =>
    rw [hm] at halt
    exact parseSegments_go_eq_of_alternating s.dir (s :: ss) halt (by simp)

/-- 无前提时对任意配置、任意笔表与任意起点，`parseSegments` 逐项保持 `Segment.toSeg` 的入口价、出口价、包络与来源
（直接调用 `Chan.Proofs.RealEndpoints.parseSegments_go_preserves_fields`）。 -/
theorem parseSegments_preserves_fields (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat) :
    (parseSegments cfg pens start).items.map (fun s => (s.entry, s.exit, s.range, s.source)) =
      ((segmentTrace cfg pens start).map Segment.toSeg).map (fun s => (s.entry, s.exit, s.range, s.source)) := by
  unfold parseSegments
  cases hm : (segmentTrace cfg pens start).map Segment.toSeg with
  | nil => rfl
  | cons s ss =>
    exact parseSegments_go_preserves_fields s.dir (s :: ss)

private theorem ofBreak_nonmain {cfg : SegRuleConfig} {d : Dir} {b a : List (Pen P)} {k : SegTermKind}
    (h : segmentBreak cfg d b a = some k) : ∃ f rest, a = f :: rest ∧ f.dir ≠ d := by
  cases ha : a with
  | nil => simp [segmentBreak, ha] at h
  | cons f rest =>
    refine ⟨f, rest, rfl, ?_⟩
    cases rest with
    | nil => simp [segmentBreak, ha] at h
    | cons s rest2 =>
      cases rest2 with
      | nil => simp [segmentBreak, ha] at h
      | cons t rest3 =>
        intro he
        unfold segmentBreak at h
        rw [ha] at h
        cases hlast : (stdFeatureSeq d (featureSeq d b)).getLast? with
        | none => simp [hlast] at h
        | some l => simp [hlast, he] at h

private theorem findSome?_exists {α β : Type _} {l : List α} {f : α → Option β} {b : β}
    (h : l.findSome? f = some b) : ∃ a, f a = some b := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
    change (match f a with | some v => some v | none => _) = some b at h
    cases e : f a with
    | some v => exact ⟨a, by simpa [e] using h⟩
    | none => exact ih (by simpa [e] using h)

private theorem nextSegment_nonmain_spec {cfg : SegRuleConfig} (hnm : cfg ≠ .main)
    {i : Nat} {l : List (Pen P)} {s : Segment P} (h : nextSegment cfg i l = some s) :
    l.head? = some s.a ∧ (s.endedBy.isSome = true →
      ∃ f rest, l.drop (3 + s.more.length) = f :: rest ∧ f.dir ≠ s.a.dir) := by
  cases l with
  | nil => simp [nextSegment] at h
  | cons p ps =>
    unfold nextSegment at h
    dsimp only at h
    simp only [ite_eq_right hnm] at h
    generalize e : List.findSome? _ _ = ans at h
    cases ans with
    | none =>
      simp only [Option.orElse_none] at h
      obtain ⟨n, hn⟩ := findSome?_exists h
      obtain ⟨hc, _, hr⟩ := segmentOfPens_spec hn
      have hp : p = s.a := by
        cases n with
        | zero => simp at hc
        | succ n => simpa using (congrArg List.head? hc)
      exact ⟨by simp [hp], by simp [hr]⟩
    | some y =>
      change some y = some s at h
      cases h
      obtain ⟨n, hn⟩ := findSome?_exists e
      split at hn
      · contradiction
      · split at hn
        · contradiction
        · rename_i k hk
          obtain ⟨hc, _, _⟩ := segmentOfPens_spec hn
          obtain ⟨f, rest, hd, hne⟩ := ofBreak_nonmain hk
          have hpos : p = s.a := by
            cases n with
            | zero => simp at hc
            | succ n => simpa using (congrArg List.head? hc)
          refine ⟨by simp [hpos], fun _ => ⟨f, rest, ?_, hpos ▸ hne⟩⟩
          have hlen := congrArg List.length hc
          simp at hlen
          have hlt : n < (p :: ps).length := by
            by_contra hge
            have hge' : (p :: ps).length ≤ n := Nat.le_of_not_lt hge
            rw [List.drop_eq_nil_iff.mpr hge'] at hd
            contradiction
          have hneq : n = 3 + s.more.length := by
            simp at hlt
            omega
          simpa [hneq] using hd

private theorem walk_nonmain_ok (cfg : SegRuleConfig) (hnm : cfg ≠ .main) (i : Nat) (l : List (Pen P)) (n : Nat) :
    (segmentTrace.walk cfg i l n).IsChain (fun s t => s.a.dir ≠ t.a.dir) ∧
    ∀ s ∈ (segmentTrace.walk cfg i l n).head?, l.head? = some s.a := by
  induction n generalizing i l with
  | zero => simp [segmentTrace.walk]
  | succ n ih =>
    cases hn : nextSegment cfg i l with
    | none => simp [segmentTrace.walk, hn]
    | some s =>
      obtain ⟨hs, hd⟩ := nextSegment_nonmain_spec hnm hn
      by_cases h : s.endedBy.isSome = true
      · simp only [segmentTrace.walk, hn, h, ↓reduceIte]
        refine ⟨?_, by simpa using hs⟩
        obtain ⟨f, rest, hl, hne⟩ := hd h
        let u := segmentTrace.walk cfg (i + (3 + s.more.length)) (l.drop (3 + s.more.length)) n
        have ht := ih (i + (3 + s.more.length)) (l.drop (3 + s.more.length))
        change u.IsChain _ ∧ (∀ t ∈ u.head?, _) at ht
        change (s :: u).IsChain _
        cases he : u with
        | nil => simp
        | cons t ts =>
          rw [List.isChain_cons_cons]
          rw [he] at ht
          have hh := ht.2 t (by simp)
          rw [hl] at hh
          have hft : f = t.a := by simpa using hh
          exact ⟨fun h' => hne (hft ▸ h'.symm), ht.1⟩
      · simp [segmentTrace.walk, hn, h, hs]

/-- 非主配置相邻段起笔方向交替：对任意满足 `cfg ≠ .main` 的配置、任意笔表与任意起点无前提成立。 -/
theorem segmentTrace_nonmain_alternates (cfg : SegRuleConfig) (hnm : cfg ≠ .main)
    (pens : List (Pen P)) (start : Nat) :
    (segmentTrace cfg pens start).IsChain (fun s₁ s₂ => s₁.a.dir ≠ s₂.a.dir) := by
  simpa only [segmentTrace, ite_eq_right hnm] using
    (walk_nonmain_ok cfg hnm start (pens.drop start) (pens.drop start).length).1

/-- 非主配置 `parseSegments` 全记录等式：对任意满足 `cfg ≠ .main` 的配置、任意笔表与任意起点，
`parseSegments cfg pens start` 的各项无前提逐项等于 `(segmentTrace cfg pens start).map Segment.toSeg`。 -/
theorem parseSegments_nonmain_eq_map_toSeg (cfg : SegRuleConfig) (hnm : cfg ≠ .main)
    (pens : List (Pen P)) (start : Nat) :
    (parseSegments cfg pens start).items = (segmentTrace cfg pens start).map Segment.toSeg := by
  unfold parseSegments
  have halt : ((segmentTrace cfg pens start).map Segment.toSeg).IsChain (fun x y => x.dir ≠ y.dir) :=
    List.isChain_map_of_isChain Segment.toSeg (fun _ _ h => h)
      (segmentTrace_nonmain_alternates cfg hnm pens start)
  cases hm : (segmentTrace cfg pens start).map Segment.toSeg with
  | nil => rfl
  | cons s ss =>
    rw [hm] at halt
    exact parseSegments_go_eq_of_alternating s.dir (s :: ss) halt (by simp)

/-- 三种具名非主配置无前提方向交替与全记录等式汇总定理。 -/
theorem parseSegments_three_nonmain_eq_map_toSeg (pens : List (Pen P)) (start : Nat) :
    let ok (cfg : SegRuleConfig) :=
      (segmentTrace cfg pens start).IsChain (fun s₁ s₂ => s₁.a.dir ≠ s₂.a.dir) ∧
      (parseSegments cfg pens start).items = (segmentTrace cfg pens start).map Segment.toSeg
    ok ⟨.thirdPenBreaksFirst, .extremeVertex⟩ ∧
    ok ⟨.anyThreePens, .eachTurningPoint⟩ ∧
    ok ⟨.anyThreePens, .extremeVertex⟩ :=
  ⟨⟨segmentTrace_nonmain_alternates _ (by decide) pens start,
    parseSegments_nonmain_eq_map_toSeg _ (by decide) pens start⟩,
   ⟨segmentTrace_nonmain_alternates _ (by decide) pens start,
    parseSegments_nonmain_eq_map_toSeg _ (by decide) pens start⟩,
   ⟨segmentTrace_nonmain_alternates _ (by decide) pens start,
    parseSegments_nonmain_eq_map_toSeg _ (by decide) pens start⟩⟩

/-! ## 五、非主配置对照路径与 `cfg ≠ .main` 逐点等式 -/

/-- 非主配置的破坏判定对照；不调用 `observeBreakMain`，保留原非主分支对 `observeBreak` 的调用。
与主干 `Chan.Defs.Base.segmentBreak` 在 `cfg ≠ .main` 下的关系由 `segmentBreak_eq_nonmainRef_of_ne_main` 给出。 -/
def nonmainRefSegmentBreak (cfg : SegRuleConfig) (d : Dir) (before after : List (Pen P)) : Option SegTermKind :=
  match (stdFeatureSeq d (featureSeq d before)).getLast?, after with
  | some l, f :: s :: t :: rest =>
    if f.dir = d || s.dir ≠ d || t.dir = d || !decide (overlapsList f.range [s.range, t.range])
      then none
    else
      let tip := f.start.pivot.extreme
      let base := f.stop.pivot.extreme
      let leftTip := if d = .up then l.range.hi else l.range.lo
      if !advances d leftTip tip then none
      else
        let i := before.length
        let m : FeatureElem P := ⟨f.range, ⟨i, i, Nat.le_refl _⟩⟩
        let mode := if hasFeatureGap l m then SegTermKind.secondFractal else SegTermKind.noGap
        if mode = .noGap && cfg.breakConfirm = .anyThreePens then
          if advances d tip s.stop.pivot.extreme || advances d tip t.stop.pivot.extreme
          then none else some .noGap
        else observeBreak d mode tip base (i + 1) [m] [] false false (s :: t :: rest)
  | _, _ => none

/-- 证明用的非主配置单段选择对照模型：不含 `.main` 的 `atTimeMain` 前缀竞争分支。
与主干 `Chan.Defs.Base.nextSegment` 在 `cfg ≠ .main` 下的关系由 `nextSegment_eq_nonmainRef_of_ne_main` 给出。 -/
def nonmainRefNextSegment (cfg : SegRuleConfig) (i : Nat) (pens : List (Pen P)) : Option (Segment P) :=
  match pens with
  | p :: _ =>
    let sizes := (List.range ((pens.length - 1) / 2)).map (fun n => 3 + 2 * n)
    let confirmed := sizes.findSome? fun n =>
      let chunk := pens.take n
      if cfg.pivot = .extremeVertex && !isExtremeVertex p.dir chunk then none
      else
        match nonmainRefSegmentBreak cfg p.dir chunk (pens.drop n) with
        | none => none
        | reason@(some _) => segmentOfPens i reason chunk
    confirmed.orElse fun _ => sizes.reverse.findSome? (fun n => segmentOfPens i none (pens.take n))
  | [] => none

/-- 证明用的非主配置追踪循环对照模型：直接沿 `walk` 迭代 `nonmainRefNextSegment`，不含 `walkMain`。
与主干 `Chan.Defs.Base.segmentTrace` 在 `cfg ≠ .main` 下的关系由 `segmentTrace_eq_nonmainRef_of_ne_main` 给出。 -/
def nonmainRefSegmentTrace (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat) : List (Segment P) :=
  let remaining := pens.drop start
  walk cfg start remaining remaining.length
where
  walk (rule : SegRuleConfig) (i : Nat) (rest : List (Pen P)) : Nat → List (Segment P)
    | 0 => []
    | fuel + 1 =>
      match nonmainRefNextSegment rule i rest with
      | none => []
      | some s =>
        let n := 3 + s.more.length
        if s.endedBy.isSome then s :: walk rule (i + n) (rest.drop n) fuel else [s]

/-- 证明用的非主配置 `parseSegments` 对照模型：在 `nonmainRefSegmentTrace` 后复用主干 `parseSegments.go`。
与主干 `Chan.Defs.Base.parseSegments` 在 `cfg ≠ .main` 下的关系由 `parseSegments_eq_nonmainRef_of_ne_main` 给出。 -/
def nonmainRefParseSegments (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat) : AltSeq P :=
  match (nonmainRefSegmentTrace cfg pens start).map Segment.toSeg with
  | [] => ⟨[], .nil⟩
  | s :: ss => (parseSegments.go s.dir (s :: ss)).1

/-- `cfg ≠ .main` 时主干 `segmentBreak` 与非主对照模型 `nonmainRefSegmentBreak` 逐点相等。 -/
theorem segmentBreak_eq_nonmainRef_of_ne_main (cfg : SegRuleConfig) (h : cfg ≠ .main)
    (d : Dir) (before after : List (Pen P)) :
    segmentBreak cfg d before after = nonmainRefSegmentBreak cfg d before after := by
  unfold segmentBreak nonmainRefSegmentBreak
  cases (stdFeatureSeq d (featureSeq d before)).getLast? with
  | none => rfl
  | some l =>
    cases after with
    | nil => rfl
    | cons f r1 =>
      cases r1 with
      | nil => rfl
      | cons s r2 =>
        cases r2 with
        | nil => rfl
        | cons t r3 =>
          dsimp only
          by_cases h1 : (f.dir = d || s.dir ≠ d || t.dir = d || !decide (overlapsList f.range [s.range, t.range])) = true
          · rw [ite_eq_left h1, ite_eq_left h1]
          · rw [ite_eq_right h1, ite_eq_right h1]
            by_cases h2 : (!advances d (if d = .up then l.range.hi else l.range.lo) f.start.pivot.extreme) = true
            · rw [ite_eq_left h2, ite_eq_left h2]
            · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right h]

/-- `cfg ≠ .main` 时主干 `nextSegment` 与非主对照模型 `nonmainRefNextSegment` 逐点相等。 -/
theorem nextSegment_eq_nonmainRef_of_ne_main (cfg : SegRuleConfig) (h : cfg ≠ .main)
    (i : Nat) (pens : List (Pen P)) :
    nextSegment cfg i pens = nonmainRefNextSegment cfg i pens := by
  unfold nextSegment nonmainRefNextSegment
  cases pens with
  | nil => rfl
  | cons p ps =>
    dsimp only
    rw [ite_eq_right h]
    congr 1
    congr 1
    funext n
    split
    · rfl
    · rw [segmentBreak_eq_nonmainRef_of_ne_main cfg h]; rfl

private theorem walk_eq_nonmainRef_of_ne_main (cfg : SegRuleConfig) (h : cfg ≠ .main) :
    ∀ (fuel i : Nat) (rest : List (Pen P)),
      segmentTrace.walk cfg i rest fuel = nonmainRefSegmentTrace.walk cfg i rest fuel
  | 0, _, _ => rfl
  | fuel + 1, i, rest => by
    unfold segmentTrace.walk nonmainRefSegmentTrace.walk
    rw [nextSegment_eq_nonmainRef_of_ne_main cfg h]
    cases nonmainRefNextSegment cfg i rest with
    | none => rfl
    | some s =>
      dsimp only
      split
      · rw [walk_eq_nonmainRef_of_ne_main cfg h]
      · rfl

/-- `cfg ≠ .main` 时主干 `segmentTrace` 与非主对照模型 `nonmainRefSegmentTrace` 逐点相等。 -/
theorem segmentTrace_eq_nonmainRef_of_ne_main (cfg : SegRuleConfig) (h : cfg ≠ .main)
    (pens : List (Pen P)) (start : Nat) :
    segmentTrace cfg pens start = nonmainRefSegmentTrace cfg pens start := by
  unfold segmentTrace nonmainRefSegmentTrace
  dsimp only
  rw [ite_eq_right h]
  exact walk_eq_nonmainRef_of_ne_main cfg h _ _ _

/-- `cfg ≠ .main` 时主干 `parseSegments` 与非主对照模型 `nonmainRefParseSegments` 逐点相等。 -/
theorem parseSegments_eq_nonmainRef_of_ne_main (cfg : SegRuleConfig) (h : cfg ≠ .main)
    (pens : List (Pen P)) (start : Nat) :
    parseSegments cfg pens start = nonmainRefParseSegments cfg pens start := by
  unfold parseSegments nonmainRefParseSegments
  rw [segmentTrace_eq_nonmainRef_of_ne_main cfg h]; rfl

/-- 三种具名非主配置与非主对照模型逐点相等的显式联合定理。 -/
theorem three_nonmain_arms_eq_nonmainRef (pens : List (Pen P)) (start : Nat) :
    (segmentTrace ⟨.thirdPenBreaksFirst, .extremeVertex⟩ pens start =
      nonmainRefSegmentTrace ⟨.thirdPenBreaksFirst, .extremeVertex⟩ pens start ∧
     parseSegments ⟨.thirdPenBreaksFirst, .extremeVertex⟩ pens start =
      nonmainRefParseSegments ⟨.thirdPenBreaksFirst, .extremeVertex⟩ pens start) ∧
    (segmentTrace ⟨.anyThreePens, .eachTurningPoint⟩ pens start =
      nonmainRefSegmentTrace ⟨.anyThreePens, .eachTurningPoint⟩ pens start ∧
     parseSegments ⟨.anyThreePens, .eachTurningPoint⟩ pens start =
      nonmainRefParseSegments ⟨.anyThreePens, .eachTurningPoint⟩ pens start) ∧
    (segmentTrace ⟨.anyThreePens, .extremeVertex⟩ pens start =
      nonmainRefSegmentTrace ⟨.anyThreePens, .extremeVertex⟩ pens start ∧
     parseSegments ⟨.anyThreePens, .extremeVertex⟩ pens start =
      nonmainRefParseSegments ⟨.anyThreePens, .extremeVertex⟩ pens start) :=
  ⟨⟨segmentTrace_eq_nonmainRef_of_ne_main _ (by decide) pens start,
    parseSegments_eq_nonmainRef_of_ne_main _ (by decide) pens start⟩,
   ⟨segmentTrace_eq_nonmainRef_of_ne_main _ (by decide) pens start,
    parseSegments_eq_nonmainRef_of_ne_main _ (by decide) pens start⟩,
   ⟨segmentTrace_eq_nonmainRef_of_ne_main _ (by decide) pens start,
    parseSegments_eq_nonmainRef_of_ne_main _ (by decide) pens start⟩⟩

end Chan.Proofs.SegLand
