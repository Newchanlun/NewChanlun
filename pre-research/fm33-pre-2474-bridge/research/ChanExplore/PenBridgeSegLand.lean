import ChanExplore.PenBridgeCore
import ChanExplore.SegLandPatchEquiv

/-!
# 主干取笔桥接第六步 `SegLand` 与补丁主配置（覆盖 A、B、D、E 项与内核见证）

本模块将纯主干核心桥 `ChanExplore.PenBridgeCore` 接到第六步定稿候选 `FM33.SegLand` 与
只改主配置补丁模型 `FM33.SegLand.Patched` 上，提供：
1. 直接以第六步 `FM33.links` 与 `FM33.geometry` 陈述的 A、B 项无前提定理（全宇宙 `P : Type u`），
   逐一显式实例化主干全部命名取笔规则（`oldPenRule`、`newPenRule`、`sixBarPenRule`、
   `disjointFractalPenRule`）、两种破平策略（`.preferEarlier`、`.preferLater`）与两种包含初向
   （`⟨.up⟩`、`⟨.down⟩`）。
2. D 项：`start ≥ pens.length`（含 `start > pens.length`）时补丁主配置与 `SegLand` 返回空列，
   并由此从全部四项一般定理中消去 `start ≤ pens.length` 前提（默认 `start = 0` 更自动成立）。
3. E 项：把四项一般定理与 M4 方向精确保真定理直接接到 `segmentBase` 对应管线上，
   去除 `ch`、`hg`、`hstart` 全部前提；同时以内核见证区分「笔表前缀稳定」与「原始 K 线追加」。
4. 非空真与边界内核见证（`decide +kernel` / `rfl`）。
-/

namespace ChanExplore.PenBridgeSegLand

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open ChanExplore.PenBridgeCore
open FM33 (links geometry)
open FM33.Absorb (Row confirmedRows)
open FM33.Step4 (rawSlice RawValidAll)
open FM33.SegLand (traceSegLand runSegLand segLand_rawValidAll segLand_wellformed
  segLand_stable_append segLand_deterministic)
open FM33.SegLand.Main (segLandTrace segLandParseSegments)
open FM33.SegLand.Patched

universe u
variable {P : Type u} [LinearOrder P]

/-! ## 第一部分：A 项与 B 项（直接以第六步 `FM33.links` 与 `FM33.geometry` 陈述） -/

/-- A 项主定理：`parsePens` 对任意取笔规则 `r`、任意合并 K 线列 `bars`、任意破平策略 `tie`
恒满足第六步共端链 `FM33.links`。 -/
theorem parsePens_isChain_fm33_links (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    (parsePens r bars tie).IsChain FM33.links :=
  parsePens_isChain_links r bars tie

/-- A 项管线版：经 `klineNormalize policy xs` 处理后的任意原始 K 线列，`parsePens` 恒满足 `FM33.links`。 -/
theorem parsePens_klineNormalize_isChain_fm33_links (policy : InitIncludePolicy) (r : PenRule)
    (xs : List (Bar P)) (tie : PenTiePolicy := .preferEarlier) :
    (parsePens r (klineNormalize policy xs) tie).IsChain FM33.links :=
  parsePens_klineNormalize_isChain_links policy r xs tie

/-- B 项分型链引理：满足 `ValidPenPair` 链的分型经 `connectPivots` 必满足双向 `FM33.geometry`（任意宇宙 `P : Type u`）。 -/
theorem connectPivots_fm33_geometry (r : PenRule) (bars : List (MergedBar P))
    (a : RetainedFractal P) (xs : List (LocalFractal P))
    (h : (a.pivot :: xs).IsChain (ValidPenPair r bars)) :
    ∀ d', FM33.geometry d' (connectPivots a xs) := by
  intro d' p hp hd
  exact FM33.forward_fits d' p hd ((connectPivots_advances_and_length r bars a xs h).1 p hp)

/-- B 项核心定理（未经包含处理的任意合并 K 线列）：对任意 `r`、`bars`、`tie`，
`parsePens r bars tie` 恒满足双向几何 `∀ d', FM33.geometry d' (parsePens r bars tie)`。 -/
theorem parsePens_fm33_geometry (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    ∀ d', FM33.geometry d' (parsePens r bars tie) := by
  intro d' p hp hd
  exact FM33.forward_fits d' p hd (parsePens_advances r bars tie p hp)

/-- B 项管线定理（经 `klineNormalize policy xs` 处理后）：对任意 `policy`、`r`、`xs`、`tie`，
`parsePens r (klineNormalize policy xs) tie` 恒满足双向几何。 -/
theorem parsePens_klineNormalize_fm33_geometry (policy : InitIncludePolicy) (r : PenRule)
    (xs : List (Bar P)) (tie : PenTiePolicy := .preferEarlier) :
    ∀ d', FM33.geometry d' (parsePens r (klineNormalize policy xs) tie) :=
  parsePens_fm33_geometry r (klineNormalize policy xs) tie

/-- 逐项显式覆盖：老笔、新笔、六根笔、严格分离分型笔，两种破平策略，以及两种初始包含方向，
全部同时满足共端 `FM33.links` 与双向几何 `FM33.geometry`。 -/
theorem parsePens_named_rules_and_policies_bridge (r : PenRule) (xs : List (Bar P))
    (bars : List (MergedBar P)) :
    let ok (ps : List (Pen P)) := ps.IsChain FM33.links ∧ ∀ d', FM33.geometry d' ps
    ok (parsePens oldPenRule bars .preferEarlier) ∧
    ok (parsePens oldPenRule bars .preferLater) ∧
    ok (parsePens newPenRule bars .preferEarlier) ∧
    ok (parsePens newPenRule bars .preferLater) ∧
    ok (parsePens sixBarPenRule bars .preferEarlier) ∧
    ok (parsePens sixBarPenRule bars .preferLater) ∧
    ok (parsePens (disjointFractalPenRule r) bars .preferEarlier) ∧
    ok (parsePens (disjointFractalPenRule r) bars .preferLater) ∧
    ok (parsePens r (klineNormalize ⟨.up⟩ xs) .preferEarlier) ∧
    ok (parsePens r (klineNormalize ⟨.up⟩ xs) .preferLater) ∧
    ok (parsePens r (klineNormalize ⟨.down⟩ xs) .preferEarlier) ∧
    ok (parsePens r (klineNormalize ⟨.down⟩ xs) .preferLater) := by
  refine ⟨⟨parsePens_isChain_fm33_links _ _ _, parsePens_fm33_geometry _ _ _⟩,
          ⟨parsePens_isChain_fm33_links _ _ _, parsePens_fm33_geometry _ _ _⟩,
          ⟨parsePens_isChain_fm33_links _ _ _, parsePens_fm33_geometry _ _ _⟩,
          ⟨parsePens_isChain_fm33_links _ _ _, parsePens_fm33_geometry _ _ _⟩,
          ⟨parsePens_isChain_fm33_links _ _ _, parsePens_fm33_geometry _ _ _⟩,
          ⟨parsePens_isChain_fm33_links _ _ _, parsePens_fm33_geometry _ _ _⟩,
          ⟨parsePens_isChain_fm33_links _ _ _, parsePens_fm33_geometry _ _ _⟩,
          ⟨parsePens_isChain_fm33_links _ _ _, parsePens_fm33_geometry _ _ _⟩,
          ⟨parsePens_klineNormalize_isChain_fm33_links _ _ _ _, parsePens_klineNormalize_fm33_geometry _ _ _ _⟩,
          ⟨parsePens_klineNormalize_isChain_fm33_links _ _ _ _, parsePens_klineNormalize_fm33_geometry _ _ _ _⟩,
          ⟨parsePens_klineNormalize_isChain_fm33_links _ _ _ _, parsePens_klineNormalize_fm33_geometry _ _ _ _⟩,
          ⟨parsePens_klineNormalize_isChain_fm33_links _ _ _ _, parsePens_klineNormalize_fm33_geometry _ _ _ _⟩⟩

/-! ## 第二部分：D 项（起点越界行为与消去 `start ≤ pens.length`） -/

/-- 补丁主配置的 `walkMain` 在空余列上对任意燃料均返回空列。 -/
theorem patched_walkMain_nil (orig : List (Pen P)) (pos : Nat → Nat) (fuel : Nat) :
    FM33.SegLand.Patched.segmentTrace.walkMain orig pos [] fuel = [] := by
  cases fuel with
  | zero => rfl
  | succ f =>
    simp [FM33.SegLand.Patched.segmentTrace.walkMain, FM33.SegLand.Patched.atTimeMain]

/-- 补丁 `segmentTrace` 在 `start ≥ pens.length`（特别含 `start > pens.length`）时对任意配置均返回空列。 -/
theorem patched_segmentTrace_eq_nil_of_le (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat)
    (hle : pens.length ≤ start) :
    FM33.SegLand.Patched.segmentTrace cfg pens start = [] := by
  have hdrop : pens.drop start = [] := List.drop_eq_nil_iff.mpr hle
  unfold FM33.SegLand.Patched.segmentTrace
  split_ifs
  · simp [hdrop, FM33.SegLand.Patched.segmentTrace.walkMain]
  · simp [hdrop, FM33.SegLand.Patched.segmentTrace.walk]

/-- 补丁 `segmentTrace .main` 在 `start > pens.length` 时返回空列。 -/
theorem patched_segmentTrace_main_eq_nil_of_gt (pens : List (Pen P)) (start : Nat)
    (hgt : pens.length < start) :
    FM33.SegLand.Patched.segmentTrace .main pens start = [] :=
  patched_segmentTrace_eq_nil_of_le .main pens start (Nat.le_of_lt hgt)

/-- 补丁 `parseSegments` 在 `start ≥ pens.length` 时返回空交替列。 -/
theorem patched_parseSegments_eq_nil_of_le (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat)
    (hle : pens.length ≤ start) :
    FM33.SegLand.Patched.parseSegments cfg pens start = ⟨[], .nil⟩ := by
  unfold FM33.SegLand.Patched.parseSegments
  rw [patched_segmentTrace_eq_nil_of_le cfg pens start hle]
  rfl

/-- 定稿 `traceSegLand` 与 `runSegLand` 在 `start ≥ pens.length` 时返回空列。 -/
theorem traceSegLand_eq_nil_of_le (pens : List (Pen P)) (start : Nat)
    (hle : pens.length ≤ start) :
    traceSegLand pens start = [] := by
  have hdrop : pens.drop start = [] := List.drop_eq_nil_iff.mpr hle
  unfold traceSegLand
  simp [hdrop, FM33.SegLand.walkLand, FM33.SegLand.walkLandWith]

theorem runSegLand_eq_nil_of_le (pens : List (Pen P)) (start : Nat)
    (hle : pens.length ≤ start) :
    runSegLand pens start = [] := by
  unfold runSegLand
  rw [traceSegLand_eq_nil_of_le pens start hle]
  rfl

/-- 去掉 `start ≤ pens.length` 后的工作行级原始切片有效定理：越界时空输出自动满足全称性质。 -/
theorem segLand_rawValidAll_any_start (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain FM33.links) (hg : ∀ d', FM33.geometry d' pens) :
    RawValidAll pens (runSegLand pens start) := by
  by_cases hs : start ≤ pens.length
  · exact segLand_rawValidAll pens start ch hg hs
  · have hnil := runSegLand_eq_nil_of_le pens start (by omega)
    rw [hnil]
    intro r hr
    simp at hr

/-- 去掉 `start ≤ pens.length` 后的工作行级完整良构定理。 -/
theorem segLand_wellformed_any_start (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain FM33.links) (hg : ∀ d', FM33.geometry d' pens) :
    let rs := traceSegLand pens start
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      start ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧
      (r.endVertex - r.seg.firstPen) % 2 = 1 ∧ r.endVertex ≤ pens.length) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen ∧ r₁.seg.a.dir ≠ r₂.seg.a.dir) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = start) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome) := by
  by_cases hs : start ≤ pens.length
  · exact segLand_wellformed pens start ch hg hs
  · have hnil := traceSegLand_eq_nil_of_le pens start (by omega)
    simp [hnil]

/-- 去掉 `start ≤ pens.length` 后的补丁主配置字段保真定理。 -/
theorem patched_main_segment_fields_any_start (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain FM33.links) (hg : ∀ d', FM33.geometry d' pens) :
    ∀ s ∈ FM33.SegLand.Patched.segmentTrace .main pens start,
      let slice := rawSlice pens s.firstPen (s.firstPen + 3 + s.more.length)
      s.a :: s.b :: s.c :: s.more = slice ∧
      s.firstPen + 3 + s.more.length ≤ pens.length ∧
      s.penSpan.first = s.firstPen ∧
      s.penSpan.last = s.firstPen + 2 + s.more.length ∧
      overlapsList s.a.range [s.b.range, s.c.range] ∧
      s.more.length % 2 = 0 ∧
      slice.IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) ∧
      advances s.a.dir s.a.start.pivot.extreme ((s.c :: s.more).getLast (by simp)).stop.pivot.extreme = true := by
  by_cases hs : start ≤ pens.length
  · exact patched_main_segment_fields pens start ch hg hs
  · rw [patched_segmentTrace_eq_nil_of_le .main pens start (by omega)]
    intro s hs'
    simp at hs'

/-- 去掉 `start ≤ pens.length` 后的补丁主配置真实高低点与跨度保真定理。 -/
theorem patched_main_toSeg_extrema_any_start (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain FM33.links) (hg : ∀ d', FM33.geometry d' pens) :
    ∀ s ∈ FM33.SegLand.Patched.segmentTrace .main pens start,
      let slice := rawSlice pens s.firstPen (s.firstPen + 3 + s.more.length)
      FM33.ComboHull.hullOfPens slice = some (s.toSeg.range, s.toSeg.source) ∧
      (∀ p ∈ slice, s.toSeg.range.lo ≤ p.range.lo) ∧
      (∃ p ∈ slice, p.range.lo = s.toSeg.range.lo) ∧
      (∀ p ∈ slice, p.range.hi ≤ s.toSeg.range.hi) ∧
      (∃ p ∈ slice, p.range.hi = s.toSeg.range.hi) := by
  by_cases hs : start ≤ pens.length
  · exact patched_main_toSeg_extrema pens start ch hg hs
  · rw [patched_segmentTrace_eq_nil_of_le .main pens start (by omega)]
    intro s hs'
    simp at hs'

/-- 去掉 `start ≤ pens.length` 后的补丁主配置完整良构定理。 -/
theorem patched_main_wellformed_any_start (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain FM33.links) (hg : ∀ d', FM33.geometry d' pens) :
    let ss := FM33.SegLand.Patched.segmentTrace .main pens start
    (∀ s ∈ ss.head?, s.firstPen = start) ∧
    ss.IsChain (fun s₁ s₂ => s₁.firstPen + 3 + s₁.more.length = s₂.firstPen ∧ s₁.a.dir ≠ s₂.a.dir) ∧
    (∀ s ∈ ss, s.firstPen + 3 + s.more.length ≤ pens.length) ∧
    (∀ s ∈ ss.dropLast, s.endedBy.isSome = true) := by
  by_cases hs : start ≤ pens.length
  · exact patched_main_wellformed pens start ch hg hs
  · have hnil := patched_segmentTrace_eq_nil_of_le .main pens start (by omega)
    simp [hnil]

/-- 去掉 `start ≤ pens.length` 后的补丁主配置已确认段延拓稳定定理：
当 `start > pens.length` 时左侧为空列，`[] <+: rhs` 自动成立。 -/
theorem patched_main_confirmed_stable_any_start (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain FM33.links)
    (hg : ∀ d', FM33.geometry d' (pens ++ extra)) :
    ((FM33.SegLand.Patched.segmentTrace .main pens start).filter fun s => s.endedBy.isSome) <+:
      ((FM33.SegLand.Patched.segmentTrace .main (pens ++ extra) start).filter fun s => s.endedBy.isSome) := by
  by_cases hs : start ≤ pens.length
  · exact patched_main_confirmed_stable pens extra start ch hg hs
  · rw [patched_segmentTrace_eq_nil_of_le .main pens start (by omega)]
    exact List.nil_prefix

/-! ## 第三部分：E 项（直接接到 `segmentBase` 管线的无前置四项一般定理与 M4 精确性） -/

/-- 打补丁后的 `segmentBase`（与 `Chan.Defs.Base.segmentBase` 结构逐字相同，仅调用补丁 `parseSegments`）。 -/
def patchedSegmentBase (policy : InitIncludePolicy) (r : PenRule := oldPenRule)
    (start : Nat := 0) (cfg : SegRuleConfig := .main) : BaseInterface .segments P where
  Input := List (Bar P)
  build xs := ⟨FM33.SegLand.Patched.parseSegments cfg (parsePens r (klineNormalize policy xs)) start⟩

private theorem alternateRanges_exact (d : Dir) (xs : List (Seg P))
    (halt : xs.IsChain (fun a b => a.dir ≠ b.dir))
    (hhead : ∀ s ∈ xs.head?, s.dir = d) :
    (alternateRanges d (xs.map fun x => (x.range, x.source))).1.items = xs := by
  induction xs generalizing d with
  | nil => rfl
  | cons a rest ih =>
    have had : a.dir = d := hhead a (by simp)
    have hrest_alt : rest.IsChain (fun x y => x.dir ≠ y.dir) := by
      cases rest with
      | nil => exact .nil
      | cons _ _ => exact (List.isChain_cons_cons.mp halt).2
    have hrest_head : ∀ s ∈ rest.head?, s.dir = d.flip := by
      cases rest with
      | nil => simp
      | cons b bs =>
        intro s hs
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hs
        subst hs
        have hne : a.dir ≠ b.dir := (List.isChain_cons_cons.mp halt).1
        rw [had] at hne
        cases hd : d <;> cases hb : b.dir <;> simp_all [Dir.flip]
    have htail := ih d.flip hrest_alt hrest_head
    simp only [List.map_cons, alternateRanges]
    rw [htail]
    cases a with
    | mk ad ar aspan =>
      simp only at had
      subst had
      rfl

/-- **E.1 管线版原始切片有效与极值保真（无任何 `ch`/`hg`/`hstart` 前提）**：
对任意 K 线序列 `xs`、任意包含策略 `policy`、任意取笔规则 `r`、任意破平策略 `tie` 与任意起点 `start` 成立。 -/
theorem pipeline_main_rawValid_and_extrema (policy : InitIncludePolicy) (r : PenRule)
    (xs : List (Bar P)) (start : Nat := 0) (tie : PenTiePolicy := .preferEarlier) :
    let pens := parsePens r (klineNormalize policy xs) tie
    RawValidAll pens (runSegLand pens start) ∧
    (∀ s ∈ FM33.SegLand.Patched.segmentTrace .main pens start,
      let slice := rawSlice pens s.firstPen (s.firstPen + 3 + s.more.length)
      s.a :: s.b :: s.c :: s.more = slice ∧
      s.firstPen + 3 + s.more.length ≤ pens.length ∧
      s.penSpan.first = s.firstPen ∧
      s.penSpan.last = s.firstPen + 2 + s.more.length ∧
      overlapsList s.a.range [s.b.range, s.c.range] ∧
      s.more.length % 2 = 0 ∧
      slice.IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) ∧
      advances s.a.dir s.a.start.pivot.extreme ((s.c :: s.more).getLast (by simp)).stop.pivot.extreme = true) ∧
    (∀ s ∈ FM33.SegLand.Patched.segmentTrace .main pens start,
      let slice := rawSlice pens s.firstPen (s.firstPen + 3 + s.more.length)
      FM33.ComboHull.hullOfPens slice = some (s.toSeg.range, s.toSeg.source) ∧
      (∀ p ∈ slice, s.toSeg.range.lo ≤ p.range.lo) ∧
      (∃ p ∈ slice, p.range.lo = s.toSeg.range.lo) ∧
      (∀ p ∈ slice, p.range.hi ≤ s.toSeg.range.hi) ∧
      (∃ p ∈ slice, p.range.hi = s.toSeg.range.hi)) := by
  dsimp only
  have ch := parsePens_klineNormalize_isChain_fm33_links policy r xs tie
  have hg := parsePens_klineNormalize_fm33_geometry policy r xs tie
  exact ⟨segLand_rawValidAll_any_start _ start ch hg,
         patched_main_segment_fields_any_start _ start ch hg,
         patched_main_toSeg_extrema_any_start _ start ch hg⟩

/-- **E.2 管线版完整良构与 M4 出口精确一致（无任何 `ch`/`hg`/`hstart` 前提）**：
补丁 `segmentTrace .main` 输出完整良构，且 `patchedSegmentBase` 的 M4 出口逐项等于 `Segment.toSeg`，
`alternateRanges` 不会篡改任何一段的方向。 -/
theorem pipeline_main_wellformed_and_m4_exact (policy : InitIncludePolicy) (r : PenRule)
    (xs : List (Bar P)) (start : Nat := 0) :
    let pens := parsePens r (klineNormalize policy xs)
    let ss := FM33.SegLand.Patched.segmentTrace .main pens start
    (∀ s ∈ ss.head?, s.firstPen = start) ∧
    ss.IsChain (fun s₁ s₂ => s₁.firstPen + 3 + s₁.more.length = s₂.firstPen ∧ s₁.a.dir ≠ s₂.a.dir) ∧
    (∀ s ∈ ss, s.firstPen + 3 + s.more.length ≤ pens.length) ∧
    (∀ s ∈ ss.dropLast, s.endedBy.isSome = true) ∧
    ((patchedSegmentBase policy r start .main).build xs).seq.items = ss.map Segment.toSeg := by
  dsimp only
  have ch := parsePens_klineNormalize_isChain_fm33_links policy r xs .preferEarlier
  have hg := parsePens_klineNormalize_fm33_geometry policy r xs .preferEarlier
  have hwf := patched_main_wellformed_any_start _ start ch hg
  refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2, ?_⟩
  simp only [patchedSegmentBase, FM33.SegLand.Patched.parseSegments]
  have halt : ((FM33.SegLand.Patched.segmentTrace .main (parsePens r (klineNormalize policy xs)) start).map
      Segment.toSeg).IsChain (fun x y => x.dir ≠ y.dir) :=
    List.isChain_map_of_isChain Segment.toSeg (fun _ _ h => h.2) hwf.2.1
  cases hm : (FM33.SegLand.Patched.segmentTrace .main (parsePens r (klineNormalize policy xs)) start).map
      Segment.toSeg with
  | nil => rfl
  | cons s ss' =>
    rw [hm] at halt
    exact alternateRanges_exact s.dir (s :: ss') halt (by simp)

/-- **E.3 管线版确定性（燃料无关，无任何 `ch`/`hg`/`hstart` 前提）**。 -/
theorem pipeline_main_deterministic (policy : InitIncludePolicy) (r : PenRule)
    (xs : List (Bar P)) (start : Nat := 0) (tie : PenTiePolicy := .preferEarlier) :
    let pens := parsePens r (klineNormalize policy xs) tie
    ∀ fuel ≥ (pens.drop start).length,
      FM33.SegLand.Patched.segmentTrace.walkMain pens (start + ·) (pens.drop start) fuel =
        FM33.SegLand.Patched.segmentTrace .main pens start :=
  patched_main_deterministic (parsePens r (klineNormalize policy xs) tie) start

/-- **E.4a 管线版笔前缀延拓稳定（无任何 `ch`/`hg`/`hstart` 前提）**：
对任意 K 线序列解析出的整条笔表 `pens`，取其任意前缀 `pens.take k` 与整条 `pens` 比较，
已确认线段列表恒保持前缀单调。 -/
theorem pipeline_main_confirmed_stable_pen_prefix (policy : InitIncludePolicy) (r : PenRule)
    (xs : List (Bar P)) (k : Nat) (start : Nat := 0) (tie : PenTiePolicy := .preferEarlier) :
    let pens := parsePens r (klineNormalize policy xs) tie
    ((FM33.SegLand.Patched.segmentTrace .main (pens.take k) start).filter fun s => s.endedBy.isSome) <+:
      ((FM33.SegLand.Patched.segmentTrace .main pens start).filter fun s => s.endedBy.isSome) := by
  dsimp only
  let pens := parsePens r (klineNormalize policy xs) tie
  have ch : (pens.take k ++ pens.drop k).IsChain FM33.links := by
    rw [List.take_append_drop]
    exact parsePens_klineNormalize_isChain_fm33_links policy r xs tie
  have hg : ∀ d', FM33.geometry d' (pens.take k ++ pens.drop k) := by
    rw [List.take_append_drop]
    exact parsePens_klineNormalize_fm33_geometry policy r xs tie
  have h := patched_main_confirmed_stable_any_start (pens.take k) (pens.drop k) start ch hg
  simpa [List.take_append_drop] using h

/-- **E.4b K 线延拓条件稳定**：当 K 线序列追加 `ys` 后保持笔表前缀不变
（`parsePens r (klineNormalize policy xs) <+: parsePens r (klineNormalize policy (xs ++ ys))`），
补丁主配置已确认线段列表自动保持前缀单调，无需另证共端、双向几何或起点有界。 -/
theorem pipeline_main_confirmed_stable_kline_of_pen_prefix (policy : InitIncludePolicy)
    (r : PenRule) (xs ys : List (Bar P)) (start : Nat := 0)
    (tie : PenTiePolicy := .preferEarlier)
    (hpref : parsePens r (klineNormalize policy xs) tie <+:
      parsePens r (klineNormalize policy (xs ++ ys)) tie) :
    ((FM33.SegLand.Patched.segmentTrace .main (parsePens r (klineNormalize policy xs) tie) start).filter
        fun s => s.endedBy.isSome) <+:
      ((FM33.SegLand.Patched.segmentTrace .main (parsePens r (klineNormalize policy (xs ++ ys)) tie) start).filter
        fun s => s.endedBy.isSome) := by
  obtain ⟨extra, heq⟩ := hpref
  have ch : (parsePens r (klineNormalize policy xs) tie ++ extra).IsChain FM33.links := by
    rw [heq]
    exact parsePens_klineNormalize_isChain_fm33_links policy r (xs ++ ys) tie
  have hg : ∀ d', FM33.geometry d' (parsePens r (klineNormalize policy xs) tie ++ extra) := by
    rw [heq]
    exact parsePens_klineNormalize_fm33_geometry policy r (xs ++ ys) tie
  have h := patched_main_confirmed_stable_any_start
    (parsePens r (klineNormalize policy xs) tie) extra start ch hg
  rwa [heq] at h

/-! ## 第四部分：内核非空真与边界见证（`decide +kernel` / `rfl`） -/

private def mkPt (v : Int) : Bar Int := ⟨v, v, le_rfl⟩

/-- 线性插值构造含 `m` 根严格单调过渡点 K 线的折线（每段含 `m+1` 步，保证所有命名规则都能成笔）。 -/
private def interpLeg (a b : Int) (steps : Nat) : List (Bar Int) :=
  (List.range steps).map fun k =>
    let v := a * (steps : Int) + (b - a) * (k : Int)
    mkPt v

private def polylineBars (steps : Nat) : List Int → List (Bar Int)
  | [] => []
  | [v] => [mkPt (v * (steps : Int))]
  | a :: b :: rest => interpLeg a b steps ++ polylineBars steps (b :: rest)

/-- 第 79 课上图折线（顶点 `[0, 10, 4, 12, 8, 10, 6, 8, 2, 6, 4, 8]`，每笔 5 步并加首尾翼，含 11 笔与 3 段）。 -/
def sample79Bars : List (Bar Int) :=
  [mkPt 1] ++ polylineBars 5 [0, 10, 4, 12, 8, 10, 6, 8, 2, 6, 4, 8] ++ [mkPt 39]

/-- 见证 1（非空真）：在 `sample79Bars` 上，四种命名取笔规则、两种破平策略、两种包含初向均产出 11 笔，
且补丁主配置在默认 `start = 0` 下产出 3 段（2 段已确认、1 段开放），排除空真。 -/
theorem witness_nonvacuous_all_rules_and_policies :
    let run (pol : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) :=
      let ps := parsePens r (klineNormalize pol sample79Bars) tie
      let ss := FM33.SegLand.Patched.segmentTrace .main ps 0
      (ps.length, ss.length, (ss.filter fun s => s.endedBy.isSome).length)
    run ⟨.up⟩ oldPenRule .preferEarlier = (11, 3, 2) ∧
    run ⟨.up⟩ oldPenRule .preferLater = (11, 3, 2) ∧
    run ⟨.down⟩ oldPenRule .preferEarlier = (11, 3, 2) ∧
    run ⟨.up⟩ newPenRule .preferEarlier = (11, 3, 2) ∧
    run ⟨.up⟩ sixBarPenRule .preferEarlier = (11, 3, 2) ∧
    run ⟨.up⟩ (disjointFractalPenRule oldPenRule) .preferEarlier = (11, 3, 2) ∧
    run ⟨.down⟩ (disjointFractalPenRule newPenRule) .preferLater = (11, 3, 2) := by
  decide +kernel

/-- 见证 2（D 项越界起点）：在 `sample79Bars` 的 11 笔输出上，`start = 11` 与 `start = 12` 均使补丁主配置返回空列与空 M4 输出。 -/
theorem witness_start_oob_empty :
    let ps := parsePens oldPenRule (klineNormalize ⟨.up⟩ sample79Bars)
    ps.length = 11 ∧
    FM33.SegLand.Patched.segmentTrace .main ps 11 = [] ∧
    FM33.SegLand.Patched.segmentTrace .main ps 12 = [] ∧
    (FM33.SegLand.Patched.parseSegments .main ps 12).items = [] := by
  decide +kernel

/-- 见证 3（绕过 `parsePens` 的类型级缺口）：主干 `Pen Int` 构造器仅约束 `kind` 异性与 `first + 3 ≤`，
本身不蕴含价格方向；手造单笔 `badPen` 合法属于 `Pen Int` 却违反 `FM33.geometry .down`，
说明 B 项桥梁定理实质依赖 `penPivots` 的 `ValidPenPair` 链，而非 `Pen` 类型自动赠送。 -/
private def mkMerged (i : Nat) (lo hi : Int) (h : lo ≤ hi) : MergedBar Int :=
  ⟨⟨lo, hi, h⟩, ⟨i, i, Nat.le_refl _⟩, i, i⟩

private def badBottom : LocalFractal Int :=
  ⟨0, mkMerged 0 11 11 le_rfl, mkMerged 1 10 10 le_rfl, mkMerged 2 11 11 le_rfl, .bottom, by decide⟩

private def badTop : LocalFractal Int :=
  ⟨3, mkMerged 3 1 1 le_rfl, mkMerged 4 2 2 le_rfl, mkMerged 5 1 1 le_rfl, .top, by decide⟩

def syntheticBackwardPen : Pen Int :=
  ⟨⟨badBottom, none, by simp⟩, ⟨badTop, some badBottom, by decide⟩, rfl⟩

theorem witness_raw_pen_type_violates_geometry :
    syntheticBackwardPen.dir = .up ∧
    syntheticBackwardPen.start.pivot.extreme = 10 ∧
    syntheticBackwardPen.stop.pivot.extreme = 2 ∧
    advances syntheticBackwardPen.dir syntheticBackwardPen.start.pivot.extreme
      syntheticBackwardPen.stop.pivot.extreme = false ∧
    ¬ FM33.geometry .down [syntheticBackwardPen] := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro hg
  have hfit := hg syntheticBackwardPen (by simp) (by decide)
  have hnear : (10 : Int) = 2 := by
    simpa [FM33.fits, FM33.near, Pen.range, syntheticBackwardPen, badBottom, badTop,
      LocalFractal.extreme, mkMerged] using hfit.1.symm
  omega

/-- 见证 4（E 项边界区分：原始 K 线追加不等同于笔表追加）：
在短折线 `xs` 上 `parsePens oldPenRule (klineNormalize ⟨.up⟩ xs)` 已有 1 支向上笔 `[0 → 4]`；
在其后仅追加两根 K 线 `[5, 4]` 后，新高顶分型 `5` 反证替换旧顶 `4`，笔表变为 `[0 → 5]`，
原笔表不再是新笔表的前缀。 -/
def klinePrefixBase : List (Bar Int) :=
  [mkPt 1, mkPt 0, mkPt 1, mkPt 2, mkPt 3, mkPt 4, mkPt 3]

def klinePrefixExtra : List (Bar Int) :=
  [mkPt 5, mkPt 4]

theorem witness_kline_append_not_pen_prefix :
    let p1 := parsePens oldPenRule (klineNormalize ⟨.up⟩ klinePrefixBase)
    let p2 := parsePens oldPenRule (klineNormalize ⟨.up⟩ (klinePrefixBase ++ klinePrefixExtra))
    p1.length = 1 ∧ p2.length = 1 ∧ p1.isPrefixOf p2 = false := by
  decide +kernel

/-- 见证 5（包含处理两种 `InitIncludePolicy` 分离但均满足桥接）：
首对 `[2, 4]` 与 `[3, 3]` 存在包含关系，`⟨.up⟩` 合并为 `[3, 4]` 而 `⟨.down⟩` 合并为 `[2, 3]`，
两者经 `parsePens` 均产出 1 笔且互不相同。 -/
def policySplitBars : List (Bar Int) :=
  [⟨2, 4, by decide⟩, mkPt 3, mkPt 1, mkPt 2, mkPt 3, mkPt 4, mkPt 5, mkPt 4]

theorem witness_init_policy_split_nonvacuous :
    let bUp := klineNormalize ⟨.up⟩ policySplitBars
    let bDn := klineNormalize ⟨.down⟩ policySplitBars
    let pUp := parsePens oldPenRule bUp
    let pDn := parsePens oldPenRule bDn
    bUp ≠ bDn ∧ pUp.length = 1 ∧ pDn.length = 1 ∧ pUp ≠ pDn := by
  decide +kernel

/-- 见证 6（未做包含处理的原始 `MergedBar` 列，含相邻等区间包含对，仍产出有效笔）：
说明 B 项定理确实不要求 `IsInclusionFree bars`。 -/
def nonInclFreeBars : List (MergedBar Int) :=
  [mkMerged 0 1 1 le_rfl, mkMerged 1 0 0 le_rfl, mkMerged 2 1 1 le_rfl,
   mkMerged 3 2 2 le_rfl, mkMerged 4 2 2 le_rfl, mkMerged 5 3 3 le_rfl,
   mkMerged 6 4 4 le_rfl, mkMerged 7 3 3 le_rfl]

theorem witness_non_inclusion_free_nonvacuous :
    ¬ IsInclusionFree nonInclFreeBars ∧
    (parsePens oldPenRule nonInclFreeBars).length = 1 := by
  refine ⟨?_, by decide +kernel⟩
  intro h
  have h34 : ¬ hasInclusion (mkMerged 3 2 2 le_rfl).range (mkMerged 4 2 2 le_rfl).range := by
    have h1 := (List.isChain_cons_cons.mp h).2
    have h2 := (List.isChain_cons_cons.mp h1).2
    have h3 := (List.isChain_cons_cons.mp h2).2
    exact (List.isChain_cons_cons.mp h3).1
  exact h34 (Or.inl ⟨le_rfl, le_rfl⟩)

/-- 见证 7（`PenTiePolicy.preferEarlier` 与 `.preferLater` 实际分离且均产出合法笔）：
在等高双顶 `[1, 0, 1, 2, 3, 4, 3, 4, 3]` 上，取早定于首顶 `first = 4`，取晚定于次顶 `first = 6`。 -/
def tieSplitBars : List (Bar Int) :=
  [mkPt 1, mkPt 0, mkPt 1, mkPt 2, mkPt 3, mkPt 4, mkPt 3, mkPt 4, mkPt 3]

theorem witness_tie_policy_split_nonvacuous :
    let bs := klineNormalize ⟨.up⟩ tieSplitBars
    let pE := parsePens oldPenRule bs .preferEarlier
    let pL := parsePens oldPenRule bs .preferLater
    pE.length = 1 ∧ pL.length = 1 ∧
    pE.map (fun p => p.stop.pivot.first) = [4] ∧
    pL.map (fun p => p.stop.pivot.first) = [6] := by
  decide +kernel

end ChanExplore.PenBridgeSegLand
