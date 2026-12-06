import ChanExplore.SegLand
import ChanExplore.ComboHull

namespace FM33.SegLand.Main

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open FM33 (links geometry)
open FM33.Absorb (Row confirmedRows openRow sizes)
open FM33.Absorb.B (rowAt segmentOfPens_endedBy)
open FM33.Combo.Variants (reduceB1)
open FM33.Step4 (rawSlice RawSegValid RawValidAll segmentOfPens_spec)
open FM33.ComboHull (hullOfPens hullOfPens_extrema)
open FM33.Table2474 (SegRow projSegs projRows)
open FM33.SegLand (atTimeLand winnerLand walkLandWith walkLand traceSegLand runSegLand
  segLand_wellformed segLand_rawValidAll segLand_stable_append segLand_deterministic)

universe u
variable {P : Type u} [LinearOrder P]

/-!
# 定稿候选 `SegLand` 接入主干 `Segment P` 与全套宇宙多态保真定理（`P : Type u`）

对 `traceSegLand pens start` 产出的每一行 `r`，取其覆盖原始笔切片 `rawSlice pens r.seg.firstPen r.endVertex`
并直接经主干构造器 `segmentOfPens r.seg.firstPen r.seg.endedBy` 构造主干 `Segment P`。
全部定理均对任意宇宙 `P : Type u` 与任意 `[LinearOrder P]` 成立。
-/

/-- 由单条工作行从原始笔列重建主干 `Segment P`（任意宇宙 `P : Type u`）。 -/
def rawSegmentOfRowLand (pens : List (Pen P)) (r : Row P) : Option (Segment P) :=
  segmentOfPens r.seg.firstPen r.seg.endedBy (rawSlice pens r.seg.firstPen r.endVertex)

/-- 接入主干类型的 `SegLand` 线段轨迹：签名与主干 `segmentTrace .main` 一致。 -/
def segLandTrace (pens : List (Pen P)) (start : Nat) : List (Segment P) :=
  (traceSegLand pens start).filterMap (rawSegmentOfRowLand pens)

/-- 接入主干 `parseSegments` 的 M4 交替区间出口。 -/
def segLandParseSegments (pens : List (Pen P)) (start : Nat) : AltSeq P :=
  match (segLandTrace pens start).map Segment.toSeg with
  | [] => ⟨[], .nil⟩
  | s :: ss => (alternateRanges s.dir ((s :: ss).map (fun x => (x.range, x.source)))).1

private def rowProjLand (r : Row P) : SegRow :=
  (r.seg.firstPen, r.endVertex, r.seg.endedBy)

private theorem row_rawValid_of_all_land (pens : List (Pen P)) (rs : List (Row P))
    (h : RawValidAll pens (projRows rs)) :
    ∀ r ∈ rs, RawSegValid pens (rowProjLand r) :=
  fun r hr => h (rowProjLand r) (List.mem_map_of_mem hr)

/-- 单行重建规约（任意宇宙 `P : Type u`）。 -/
theorem rawSegmentOfRowLand_of_valid (pens : List (Pen P)) (r : Row P)
    (hv : RawSegValid pens (rowProjLand r)) :
    ∃ s : Segment P,
      rawSegmentOfRowLand pens r = some s ∧
      s.firstPen = r.seg.firstPen ∧
      s.firstPen + 3 + s.more.length = r.endVertex ∧
      s.endedBy = r.seg.endedBy ∧
      s.a :: s.b :: s.c :: s.more = rawSlice pens r.seg.firstPen r.endVertex ∧
      s.penSpan.first = r.seg.firstPen ∧
      s.penSpan.last + 1 = r.endVertex := by
  obtain ⟨hlt, hle, hsome⟩ := hv
  dsimp [rowProjLand] at hlt hle hsome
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

private theorem filterMap_proj_eq_land (pens : List (Pen P)) (rs : List (Row P))
    (hall : ∀ r ∈ rs, RawSegValid pens (rowProjLand r)) :
    projSegs (rs.filterMap (rawSegmentOfRowLand pens)) = projRows rs ∧
    (rs.filterMap (rawSegmentOfRowLand pens)).length = rs.length ∧
    (∀ s ∈ rs.filterMap (rawSegmentOfRowLand pens),
      ∃ r ∈ rs, rawSegmentOfRowLand pens r = some s) := by
  induction rs with
  | nil => simp [projSegs, projRows]
  | cons r rs ih =>
    have hvr : RawSegValid pens (rowProjLand r) := hall r (by simp)
    have hrest : ∀ x ∈ rs, RawSegValid pens (rowProjLand x) := fun x hx => hall x (List.mem_cons_of_mem _ hx)
    obtain ⟨s, hs, hfp, hendV, hend, _, _, _⟩ := rawSegmentOfRowLand_of_valid pens r hvr
    obtain ⟨hproj, hlen, hmem⟩ := ih hrest
    simp only [List.filterMap_cons, hs, projSegs, projRows, List.map_cons, List.length_cons]
    refine ⟨?_, by omega, ?_⟩
    · exact congrArg₂ List.cons (by rw [hendV, hfp, hend]) hproj
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨r, by simp, hs⟩
      · obtain ⟨r', hr', hsr'⟩ := hmem x hx'
        exact ⟨r', List.mem_cons_of_mem _ hr', hsr'⟩

/-- 核心对齐定理（任意宇宙 `P : Type u`）：`segLandTrace` 与 `runSegLand` 的切点与终结类型逐段相等，零丢行。 -/
theorem segLandTrace_proj_eq (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length) :
    projSegs (segLandTrace pens start) = runSegLand pens start :=
  (filterMap_proj_eq_land pens (traceSegLand pens start)
    (row_rawValid_of_all_land pens _ (segLand_rawValidAll pens start ch hg hs))).1

/-- 段数守恒定理（任意宇宙 `P : Type u`）。 -/
theorem segLandTrace_length_eq (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length) :
    (segLandTrace pens start).length = (traceSegLand pens start).length :=
  (filterMap_proj_eq_land pens (traceSegLand pens start)
    (row_rawValid_of_all_land pens _ (segLand_rawValidAll pens start ch hg hs))).2.1

/-- 原始笔切片与主干 `Segment` 全部字段定理（任意宇宙 `P : Type u`）。 -/
theorem segLandTrace_segment_fields (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length) :
    ∀ s ∈ segLandTrace pens start,
      let slice := rawSlice pens s.firstPen (s.firstPen + 3 + s.more.length)
      s.a :: s.b :: s.c :: s.more = slice ∧
      s.firstPen + 3 + s.more.length ≤ pens.length ∧
      s.penSpan.first = s.firstPen ∧
      s.penSpan.last = s.firstPen + 2 + s.more.length ∧
      overlapsList s.a.range [s.b.range, s.c.range] ∧
      s.more.length % 2 = 0 ∧
      slice.IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) ∧
      advances s.a.dir s.a.start.pivot.extreme ((s.c :: s.more).getLast (by simp)).stop.pivot.extreme = true := by
  have hall := row_rawValid_of_all_land pens _ (segLand_rawValidAll pens start ch hg hs)
  have hmem := (filterMap_proj_eq_land pens (traceSegLand pens start) hall).2.2
  intro s hsmem
  obtain ⟨r, hr, hsr⟩ := hmem s hsmem
  have hvr := hall r hr
  obtain ⟨s', hs', hfp, hendV, _, hslice, _, _⟩ := rawSegmentOfRowLand_of_valid pens r hvr
  have hss' : s' = s := Option.some.inj (hs'.symm.trans hsr)
  subst hss'
  have hslice_eq : s'.a :: s'.b :: s'.c :: s'.more = rawSlice pens s'.firstPen (s'.firstPen + 3 + s'.more.length) := by
    rw [hendV, hfp]; exact hslice
  refine ⟨hslice_eq, ?_, rfl, rfl, s'.common, s'.evenTail, hslice_eq ▸ s'.chain, s'.forward⟩
  have hle := hvr.2.1
  dsimp [rowProjLand] at hle; omega

/-- 实际高低价与 K 线跨度保真定理（任意宇宙 `P : Type u`）。 -/
theorem segLandTrace_toSeg_extrema (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length) :
    ∀ s ∈ segLandTrace pens start,
      let slice := rawSlice pens s.firstPen (s.firstPen + 3 + s.more.length)
      hullOfPens slice = some (s.toSeg.range, s.toSeg.source) ∧
      (∀ p ∈ slice, s.toSeg.range.lo ≤ p.range.lo) ∧
      (∃ p ∈ slice, p.range.lo = s.toSeg.range.lo) ∧
      (∀ p ∈ slice, p.range.hi ≤ s.toSeg.range.hi) ∧
      (∃ p ∈ slice, p.range.hi = s.toSeg.range.hi) := by
  have hfields := segLandTrace_segment_fields pens start ch hg hs
  intro s hsmem
  obtain ⟨hslice_eq, _⟩ := hfields s hsmem
  have hhull : hullOfPens (rawSlice pens s.firstPen (s.firstPen + 3 + s.more.length)) =
      some (s.toSeg.range, s.toSeg.source) := by
    rw [← hslice_eq]; rfl
  exact ⟨hhull, hullOfPens_extrema hhull⟩

/-- `Segment` 级完整良构定理（任意宇宙 `P : Type u`）。 -/
theorem segLandTrace_wellformed (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length) :
    let ss := segLandTrace pens start
    (∀ s ∈ ss.head?, s.firstPen = start) ∧
    ss.IsChain (fun s₁ s₂ => s₁.firstPen + 3 + s₁.more.length = s₂.firstPen ∧ s₁.a.dir ≠ s₂.a.dir) ∧
    (∀ s ∈ ss.dropLast, s.endedBy.isSome) := by
  have hall := row_rawValid_of_all_land pens _ (segLand_rawValidAll pens start ch hg hs)
  have hwf := segLand_wellformed pens start ch hg hs
  have haux : ∀ (rs : List (Row P)),
      (∀ r ∈ rs, RawSegValid pens (rowProjLand r)) →
      rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen ∧ r₁.seg.a.dir ≠ r₂.seg.a.dir) →
      (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome) →
      let ss := rs.filterMap (rawSegmentOfRowLand pens)
      (∀ s ∈ ss.head?, ∃ r ∈ rs.head?, s.firstPen = r.seg.firstPen) ∧
      ss.IsChain (fun s₁ s₂ => s₁.firstPen + 3 + s₁.more.length = s₂.firstPen ∧ s₁.a.dir ≠ s₂.a.dir) ∧
      (∀ s ∈ ss.dropLast, s.endedBy.isSome) := by
    intro rs hrall hrch hrdl
    induction rs with
    | nil => simp
    | cons r rs ih =>
      obtain ⟨s, hs_eq, hfp, hendV, hend, hslice, _, _⟩ := rawSegmentOfRowLand_of_valid pens r (hrall r (by simp))
      have hrest_all : ∀ x ∈ rs, RawSegValid pens (rowProjLand x) := fun x hx => hrall x (List.mem_cons_of_mem _ hx)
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
        obtain ⟨s2, hs2_eq, hfp2, _, _, hslice2, _, _⟩ := rawSegmentOfRowLand_of_valid pens r2 (hrest_all r2 (by simp))
        have hs_dir_ne : s.a.dir ≠ s2.a.dir := by
          have hs_mem : s.a :: s.b :: s.c :: s.more = rawSlice pens r.seg.firstPen r.endVertex := hslice
          have hs2_mem : s2.a :: s2.b :: s2.c :: s2.more = rawSlice pens r2.seg.firstPen r2.endVertex := hslice2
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
            rw [hs_mem, hlen_s] at hgl
            simp only [rawSlice, List.getElem?_take, List.getElem?_drop] at hgl
            have hcond : r.endVertex - r.seg.firstPen - 1 < r.endVertex - r.seg.firstPen := by omega
            rw [ite_eq_left hcond] at hgl
            simpa [show r.seg.firstPen + (r.endVertex - r.seg.firstPen - 1) = r.endVertex - 1 by omega] using hgl
          have hget_next : pens[r.endVertex]? = some s2.a := by
            have h0 : (s2.a :: s2.b :: s2.c :: s2.more)[0]? = some s2.a := rfl
            rw [hs2_mem] at h0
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
          have hlink : links ((s.c :: s.more).getLast (by simp)) s2.a := by
            have hidx : r.endVertex - 1 + 1 = r.endVertex := by omega
            rw [← h1, ← h2]; simpa [hidx] using hpair
          rw [hlast_is_odd]
          exact FM33.Absorb.dir_next hlink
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
  obtain ⟨hhd, hch', hdl'⟩ := haux (traceSegLand pens start) hall hwf.2.1 hwf.2.2.2
  refine ⟨?_, hch', hdl'⟩
  intro s hsmem
  obtain ⟨r, hr, hfp⟩ := hhd s hsmem
  rw [hfp]
  exact hwf.2.2.1 r hr

private theorem walkLand_confirmIdx_eq_endedBy (pos : Nat → Nat) (ps : List (Pen P)) (fuel : Nat) :
    ∀ r ∈ walkLand pos ps fuel, r.confirmIdx.isSome = r.seg.endedBy.isSome := by
  induction fuel generalizing pos ps with
  | zero => intro r hr; simp [walkLand, walkLandWith] at hr
  | succ f ih =>
    intro r hr
    simp only [walkLand, walkLandWith] at hr
    cases hw : winnerLand 0 0 ps with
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
          FM33.SegLand.winnerLand_base_props ps w hw
        simp [rowAt, hend, hci]
      · exact ih _ _ r hmem

/-- `Segment` 级延拓稳定定理（任意宇宙 `P : Type u`）：
在共端链、双向几何与合法起点下，追加任意新笔后，`segLandTrace` 输出的已确认 `Segment P` 完整列表保持前缀不变。 -/
theorem segLandTrace_confirmed_stable (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d', geometry d' (pens ++ extra))
    (hs : start ≤ pens.length) :
    ((segLandTrace pens start).filter fun s => s.endedBy.isSome) <+:
      ((segLandTrace (pens ++ extra) start).filter fun s => s.endedBy.isSome) := by
  have chP : pens.IsChain links := (List.isChain_append.mp ch).1
  have hgP : ∀ d', geometry d' pens := fun d' q hq => hg d' q (List.mem_append_left _ hq)
  have hallP := row_rawValid_of_all_land pens _ (segLand_rawValidAll pens start chP hgP hs)
  have hallPE := row_rawValid_of_all_land (pens ++ extra) _ (segLand_rawValidAll (pens ++ extra) start ch hg (by simp; omega))
  have hsyncP : ∀ r ∈ traceSegLand pens start, r.confirmIdx.isSome = r.seg.endedBy.isSome :=
    walkLand_confirmIdx_eq_endedBy _ _ _
  have hsyncPE : ∀ r ∈ traceSegLand (pens ++ extra) start, r.confirmIdx.isSome = r.seg.endedBy.isSome :=
    walkLand_confirmIdx_eq_endedBy _ _ _
  have hpref := segLand_stable_append pens extra start ch hg
  have hfilter_comm : ∀ (ps : List (Pen P)) (rs : List (Row P)),
      (∀ r ∈ rs, RawSegValid ps (rowProjLand r)) →
      (∀ r ∈ rs, r.confirmIdx.isSome = r.seg.endedBy.isSome) →
      (rs.filterMap (rawSegmentOfRowLand ps)).filter (fun s => s.endedBy.isSome) =
        (confirmedRows rs).filterMap (rawSegmentOfRowLand ps) := by
    intro ps rs hall hsync
    induction rs with
    | nil => simp [confirmedRows]
    | cons r rs ih =>
      obtain ⟨s, hs_eq, _, _, hend, _, _, _⟩ := rawSegmentOfRowLand_of_valid ps r (hall r (by simp))
      have hsr := hsync r (by simp)
      have hrest := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        (fun x hx => hsync x (List.mem_cons_of_mem _ hx))
      simp only [List.filterMap_cons, hs_eq, confirmedRows, List.filter_cons, hend, hsr]
      cases h : r.seg.endedBy.isSome
      · simp [confirmedRows, hrest]
      · simp [confirmedRows, hs_eq, hrest]
  rw [segLandTrace, segLandTrace, hfilter_comm pens _ hallP hsyncP, hfilter_comm (pens ++ extra) _ hallPE hsyncPE]
  have hraw_eq : ∀ r ∈ confirmedRows (traceSegLand pens start),
      rawSegmentOfRowLand (pens ++ extra) r = rawSegmentOfRowLand pens r := by
    intro r hr
    have hmem : r ∈ traceSegLand pens start := (List.mem_filter.mp hr).1
    have hvr := hallP r hmem
    unfold rawSegmentOfRowLand rawSlice
    have hle1 : r.seg.firstPen ≤ pens.length := by
      have := hvr.1; have := hvr.2.1; dsimp [rowProjLand] at *; omega
    have hle2 : r.endVertex - r.seg.firstPen ≤ (pens.drop r.seg.firstPen).length := by
      simp only [List.length_drop]; have := hvr.2.1; dsimp [rowProjLand] at *; omega
    rw [List.drop_append_of_le_length hle1, List.take_append_of_le_length hle2]
  obtain ⟨z, hz⟩ := hpref
  rw [← hz, List.filterMap_append]
  have heq_map : (confirmedRows (traceSegLand pens start)).filterMap (rawSegmentOfRowLand (pens ++ extra)) =
      (confirmedRows (traceSegLand pens start)).filterMap (rawSegmentOfRowLand pens) := by
    apply List.filterMap_congr
    intro r hr
    exact hraw_eq r hr
  rw [heq_map]
  exact List.prefix_append _ _

/-- `Segment` 级燃料无关确定性定理（任意宇宙 `P : Type u`）。 -/
theorem segLandTrace_deterministic (pens : List (Pen P)) (start fuel : Nat)
    (hf : (pens.drop start).length ≤ fuel) :
    (walkLand (start + ·) (pens.drop start) fuel).filterMap (rawSegmentOfRowLand pens) =
      segLandTrace pens start := by
  unfold segLandTrace
  rw [segLand_deterministic pens start fuel hf]

end FM33.SegLand.Main
