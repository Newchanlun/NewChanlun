import ChanExplore.Combo
import ChanExplore.Candidates2474

namespace FM33.ComboHull

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
open FM33.Absorb (Cut Row Win sizes cutAt openRow)
open FM33.Absorb.B (sweep edit reduceB shift rowAt)
open FM33.Combo (atTime81 winner81 walkB81 traceB81)

variable {P : Type _} [LinearOrder P]

/-- 由非空原始笔列表直接取实际包络区间与原始 K 线跨度（对齐 `Segment.toSeg` 的包络语义，
但不经过约化笔列，保留段内被并入笔的全部实际高低点）。 -/
def hullOfPens : List (Pen P) → Option (Bar P × Span)
  | [] => none
  | p :: ps =>
    some (hullInterval p.range (ps.map Pen.range),
      ps.foldl (fun sp q => sp.join q.source) p.source)

/-- `ComboHull` 单段记录：保留组合候选 `Row`（切点、约化段、终结类型与确认时刻），
另附覆盖的原始笔范围 `[origStart, origEnd)`、原始笔切片及按原始笔所取的实际区间与跨度。 -/
structure HullRow (P : Type _) [LinearOrder P] where
  row : Row P
  origStart : Nat
  origEnd : Nat
  origPens : List (Pen P)
  actualRange : Option (Bar P)
  actualSource : Option Span
  deriving DecidableEq

/-- 将 `HullRow` 转为基于实际区间的 `Seg P`（若覆盖原始笔非空，恒为 `some`）。 -/
def HullRow.toSeg? (h : HullRow P) : Option (Seg P) :=
  match h.actualRange, h.actualSource with
  | some r, some sp => some ⟨h.row.seg.a.dir, r, sp⟩
  | _, _ => none

/-- 基于原始笔实际区间的标准化端点视图（对齐 `078:58` 与 `standardizeSegment`）。 -/
def HullRow.standardize? (h : HullRow P) : Option (P × P) :=
  h.actualRange.map fun r =>
    if h.row.seg.a.dir = .up then (r.lo, r.hi) else (r.hi, r.lo)

/-- 为单条组合候选输出行附挂其覆盖的原始笔切片与实际区间。 -/
def attachHull (origPens : List (Pen P)) (r : Row P) : HullRow P :=
  let s := r.seg.firstPen
  let e := r.endVertex
  let covered := (origPens.drop s).take (e - s)
  let hs := hullOfPens covered
  ⟨r, s, e, covered, hs.map Prod.fst, hs.map Prod.snd⟩

/-- `ComboHull` 主入口：切点与终结类型同组合候选 `Combo.traceB81`，
每段另带覆盖的原始笔范围并按原始笔取实际区间。 -/
def traceHull (origPens : List (Pen P)) (start : Nat) : List (HullRow P) :=
  (traceB81 origPens start).map (attachHull origPens)

/-- 投影 `ComboHull` 的切点与终结类型摘要，用于与 `Table2474.runC7` 对拍。 -/
def projHull (hs : List (HullRow P)) : List FM33.Table2474.SegRow :=
  hs.map fun h => (h.origStart, h.origEnd, h.row.seg.endedBy)

/-! ## 一、切点与终结类型与组合候选逐点相同 -/

theorem traceHull_rows_eq_combo (pens : List (Pen P)) (start : Nat) :
    (traceHull pens start).map HullRow.row = traceB81 pens start := by
  simp [traceHull, List.map_map, Function.comp_def, attachHull]

theorem traceHull_cuts_eq_combo (pens : List (Pen P)) (start : Nat) :
    projHull (traceHull pens start) = FM33.Table2474.runC7 pens start := by
  simp [projHull, traceHull, List.map_map, Function.comp_def, attachHull,
    FM33.Table2474.runC7, FM33.Table2474.projRows]

/-! ## 二、`hullInterval` 与 `hullOfPens` 的实际最高与最低极值定理 -/

theorem hullInterval_extrema (a : Bar P) (bs : List (Bar P)) :
    let h := hullInterval a bs
    (∀ b ∈ a :: bs, h.lo ≤ b.lo) ∧
    (∃ b ∈ a :: bs, b.lo = h.lo) ∧
    (∀ b ∈ a :: bs, b.hi ≤ h.hi) ∧
    (∃ b ∈ a :: bs, b.hi = h.hi) := by
  induction bs generalizing a with
  | nil =>
    refine ⟨?_, ⟨a, by simp, rfl⟩, ?_, ⟨a, by simp, rfl⟩⟩
    · intro b hb; simp at hb; subst hb; exact le_rfl
    · intro b hb; simp at hb; subst hb; exact le_rfl
  | cons b bs ih =>
    let a' : Bar P := ⟨min a.lo b.lo, max a.hi b.hi,
      le_trans (min_le_left _ _) (le_trans a.ordered (le_max_left _ _))⟩
    have hstep : hullInterval a (b :: bs) = hullInterval a' bs := rfl
    obtain ⟨hlo_le, ⟨x, hx_mem, hx_eq⟩, hhi_le, ⟨y, hy_mem, hy_eq⟩⟩ := ih a'
    rw [hstep]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | hmem
      · exact le_trans (hlo_le a' (by simp)) (min_le_left _ _)
      · exact le_trans (hlo_le a' (by simp)) (min_le_right _ _)
      · exact hlo_le c (List.mem_cons_of_mem _ hmem)
    · simp only [List.mem_cons] at hx_mem
      rcases hx_mem with rfl | hmem
      · rcases le_total a.lo b.lo with hab | hba
        · refine ⟨a, by simp, ?_⟩
          simpa [a', min_eq_left hab] using hx_eq
        · refine ⟨b, by simp, ?_⟩
          simpa [a', min_eq_right hba] using hx_eq
      · exact ⟨x, by simp [hmem], hx_eq⟩
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | hmem
      · exact le_trans (le_max_left _ _) (hhi_le a' (by simp))
      · exact le_trans (le_max_right _ _) (hhi_le a' (by simp))
      · exact hhi_le c (List.mem_cons_of_mem _ hmem)
    · simp only [List.mem_cons] at hy_mem
      rcases hy_mem with rfl | hmem
      · rcases le_total a.hi b.hi with hab | hba
        · refine ⟨b, by simp, ?_⟩
          simpa [a', max_eq_right hab] using hy_eq
        · refine ⟨a, by simp, ?_⟩
          simpa [a', max_eq_left hba] using hy_eq
      · exact ⟨y, by simp [hmem], hy_eq⟩

theorem hullOfPens_extrema {ps : List (Pen P)} {r : Bar P} {sp : Span}
    (h : hullOfPens ps = some (r, sp)) :
    (∀ q ∈ ps, r.lo ≤ q.range.lo) ∧
    (∃ q ∈ ps, q.range.lo = r.lo) ∧
    (∀ q ∈ ps, q.range.hi ≤ r.hi) ∧
    (∃ q ∈ ps, q.range.hi = r.hi) := by
  cases ps with
  | nil => simp [hullOfPens] at h
  | cons p qs =>
    simp only [hullOfPens, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hr, _⟩ := h
    subst hr
    obtain ⟨hlo, ⟨x, hx_mem, hx_eq⟩, hhi, ⟨y, hy_mem, hy_eq⟩⟩ :=
      hullInterval_extrema p.range (qs.map Pen.range)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact hlo q.range (by simp)
      · exact hlo q.range (List.mem_cons_of_mem _ (List.mem_map_of_mem hmem))
    · rcases List.mem_cons.mp hx_mem with rfl | hmem
      · exact ⟨p, by simp, hx_eq⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
        exact ⟨q, List.mem_cons_of_mem _ hq, hx_eq⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact hhi q.range (by simp)
      · exact hhi q.range (List.mem_cons_of_mem _ (List.mem_map_of_mem hmem))
    · rcases List.mem_cons.mp hy_mem with rfl | hmem
      · exact ⟨p, by simp, hy_eq⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
        exact ⟨q, List.mem_cons_of_mem _ hq, hy_eq⟩

/-! ## 三、坐标覆盖非空性与每段实际区间精确定理 -/

private def PosValid (N len : Nat) (pos : Nat → Nat) : Prop :=
  (∀ u v, u < v → v ≤ len → pos u < pos v) ∧
  (0 < len → pos len ≤ N)

private theorem sizes_mem_bounds {len n : Nat} (h : n ∈ sizes len) :
    3 ≤ n ∧ n ≤ len := by
  simp only [sizes, List.mem_map, List.mem_range] at h
  obtain ⟨j, hj, rfl⟩ := h
  omega

private theorem segmentOfPens_firstPen {i : Nat} {r : Option SegTermKind} {xs : List (Pen P)}
    {s : Segment P} (h : segmentOfPens i r xs = some s) : s.firstPen = i := by
  cases xs with
  | nil => simp [segmentOfPens] at h
  | cons a xs =>
    cases xs with
    | nil => simp [segmentOfPens] at h
    | cons b xs =>
      cases xs with
      | nil => simp [segmentOfPens] at h
      | cons c xs =>
        simp only [segmentOfPens] at h
        split at h
        · cases h; rfl
        · simp at h

private theorem openRow_bounds {ps : List (Pen P)} {r : Row P}
    (h : openRow 0 0 ps = some r) :
    r.seg.firstPen = 0 ∧ 3 ≤ r.endVertex ∧ r.endVertex ≤ ps.length := by
  unfold openRow at h
  obtain ⟨n, hn_mem, hn_eq⟩ := List.exists_of_findSome?_eq_some h
  have hn_mem' : n ∈ sizes ps.length := by simpa using hn_mem
  obtain ⟨h3, hle⟩ := sizes_mem_bounds hn_mem'
  obtain ⟨s, hs, hr⟩ := Option.map_eq_some_iff.mp hn_eq
  subst r
  exact ⟨segmentOfPens_firstPen hs, by simpa using h3, by simpa using hle⟩

private theorem breakPure81_after_len {d : Dir} {before after : List (Pen P)} {r : SegTermKind}
    (h : FM33.Combo.breakPure81 d before after = some r) :
    3 ≤ after.length := by
  unfold FM33.Combo.breakPure81 at h
  cases hlast : (stdFeatureSeq d (featureSeq d before)).getLast? with
  | none => rw [hlast] at h; simp at h
  | some l =>
    rw [hlast] at h
    cases after with
    | nil => simp at h
    | cons f rest1 =>
      cases rest1 with
      | nil => simp at h
      | cons s rest2 =>
        cases rest2 with
        | nil => simp at h
        | cons t rest3 => simp

private theorem cutAt_extra_le {d : Dir} {f : Pen P} {xs : List (Pen P)} {k : Nat} {c : Cut P}
    (hk : k = xs.length) (h : cutAt d f xs k = some c) :
    c.extra ≤ k := by
  unfold cutAt at h
  dsimp only at h
  split at h
  · simp at h; subst c; dsimp only; omega
  · cases hget : (f :: xs)[FM33.Absorb.mark d f.start.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k)]? with
    | none => simp [hget] at h
    | some p =>
      rw [hget] at h
      cases hsp : FM33.Absorb.splice? f p with
      | none => simp [hsp] at h
      | some g =>
        simp [hsp] at h
        subst c
        have hlt : FM33.Absorb.mark d f.start.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k) <
            (f :: xs).length := by
          by_contra hge
          have : (f :: xs)[FM33.Absorb.mark d f.start.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k)]? = none :=
            List.getElem?_eq_none (Nat.le_of_not_lt hge)
          rw [this] at hget
          contradiction
        simp only [List.length_cons] at hlt
        dsimp only
        omega

private theorem atTime81_bounds {ps : List (Pen P)} {w : Win P}
    (h : atTime81 0 0 ps = some w) :
    w.row.seg.firstPen = 0 ∧
    w.row.endVertex = w.size ∧
    3 ≤ w.size ∧
    w.size + 3 ≤ ps.length ∧
    w.row.confirmIdx = some (ps.length - w.size - 1) ∧
    w.cut.extra ≤ ps.length - w.size - 1 := by
  unfold atTime81 at h
  cases hhead : ps.head? with
  | none => simp [hhead] at h
  | some a =>
    rw [hhead] at h
    dsimp only [bind, Option.bind] at h
    obtain ⟨n, hn_mem, hn_eq⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨h3, hle⟩ := sizes_mem_bounds hn_mem
    cases hbr : FM33.Combo.breakPure81 a.dir (ps.take n) (ps.drop n) with
    | none => simp [hbr] at hn_eq
    | some r =>
      rw [hbr] at hn_eq; dsimp only at hn_eq
      have hafter3 : 3 ≤ (ps.drop n).length := breakPure81_after_len hbr
      simp only [List.length_drop] at hafter3
      cases hseg : segmentOfPens 0 (some r) (ps.take n) with
      | none => simp [hseg] at hn_eq
      | some s =>
        rw [hseg] at hn_eq; dsimp only at hn_eq
        cases haf : (ps.drop n).head? with
        | none => simp [haf] at hn_eq
        | some f =>
          rw [haf] at hn_eq; dsimp only at hn_eq
          have htail_len : (ps.drop n).tail.length = (ps.drop n).length - 1 := by simp; omega
          by_cases hr : r = .noGap
          · rw [ite_eq_left hr] at hn_eq
            cases hcut : cutAt a.dir f (ps.drop n).tail ((ps.drop n).length - 1) with
            | none => rw [hcut] at hn_eq; simp at hn_eq
            | some c =>
              rw [hcut] at hn_eq
              simp only [Option.some.injEq, pure] at hn_eq
              subst w
              have hex := cutAt_extra_le htail_len.symm hcut
              simp only [List.length_drop] at hex
              exact ⟨segmentOfPens_firstPen hseg, by simp, h3, by dsimp only; omega, by simp, hex⟩
          · rw [ite_eq_right hr] at hn_eq
            simp only [Option.some.injEq, pure] at hn_eq
            subst w
            exact ⟨segmentOfPens_firstPen hseg, by simp, h3, by dsimp only; omega, by simp, Nat.zero_le _⟩

private theorem winner81_bounds {ps : List (Pen P)} {w : Win P}
    (h : winner81 0 0 ps = some w) :
    w.row.seg.firstPen = 0 ∧
    w.row.endVertex = w.size ∧
    3 ≤ w.size ∧
    w.size + 3 ≤ ps.length ∧
    w.cut.extra ≤ w.row.confirmIdx.getD 0 ∧
    w.size + 1 + w.row.confirmIdx.getD 0 ≤ ps.length := by
  unfold winner81 at h
  obtain ⟨pref, hpref_mem, hpref_eq⟩ := List.exists_of_findSome?_eq_some h
  have hpref : pref <+: ps := (List.mem_inits _ _).mp hpref_mem
  have hplen : pref.length ≤ ps.length := hpref.length_le
  obtain ⟨hfp, hev, h3, h3le, hci, hex⟩ := atTime81_bounds hpref_eq
  refine ⟨hfp, hev, h3, by omega, ?_, ?_⟩
  · rw [hci]; exact hex
  · rw [hci]; simp; omega

private theorem sweep_len (a : Pen P) (xs : List (Pen P)) :
    ((sweep a xs).apply xs).length + (sweep a xs).extra = xs.length + 1 ∧
    (sweep a xs).extra ≤ xs.length := by
  induction xs using List.twoStepInduction generalizing a with
  | nil => simp [sweep, Cut.apply]
  | singleton x => simp [sweep, Cut.apply]
  | cons_cons x b bs ih _ =>
    unfold sweep
    split
    · split
      · rename_i g _
        obtain ⟨hlen, hex⟩ := ih g
        simp only [Cut.apply, List.length_cons, List.length_drop] at hlen ⊢
        omega
      · simp [Cut.apply]
    · simp [Cut.apply]

private theorem edit_len (j : Nat) (as : List (Pen P)) :
    (edit j as).1.length + (edit j as).2 = as.length := by
  induction j generalizing as with
  | zero =>
    cases as with
    | nil => simp [edit]
    | cons a xs =>
      simp only [edit]
      exact (sweep_len a xs).1
  | succ j ih =>
    cases as with
    | nil => simp [edit]
    | cons a xs =>
      simp only [edit, List.length_cons]
      have h := ih xs
      omega

private theorem reduceB_len (c : Cut P) (kind : Option SegTermKind) (k : Nat) (xs : List (Pen P))
    (hex : c.extra ≤ xs.length) :
    (reduceB c kind k xs).1.length + (reduceB c kind k xs).2 + c.extra = xs.length + 1 := by
  unfold reduceB
  split
  · have he := edit_len (k - c.extra) (c.apply xs)
    simp only [Cut.apply, List.length_cons, List.length_drop] at he ⊢
    omega
  · simp only [Cut.apply, List.length_cons, List.length_drop]
    omega

private theorem shift_valid {N len n e j h qlen : Nat} {pos : Nat → Nat}
    (hpos : PosValid N len pos)
    (hlen : n + qlen + e + h = len) :
    PosValid N qlen (shift pos n e j h) := by
  obtain ⟨hmono, htop⟩ := hpos
  constructor
  · intro u v huv hv
    unfold shift
    apply hmono
    · split_ifs <;> omega
    · split_ifs <;> omega
  · intro hqpos
    unfold shift
    have hle_len : n + qlen + (if 0 < qlen then e else 0) + (if j < qlen then h else 0) ≤ len := by
      split_ifs <;> omega
    have hlt_or_eq : n + qlen + (if 0 < qlen then e else 0) + (if j < qlen then h else 0) < len ∨
        n + qlen + (if 0 < qlen then e else 0) + (if j < qlen then h else 0) = len :=
      Nat.lt_or_eq_of_le hle_len
    have hlen_pos : 0 < len := by omega
    rcases hlt_or_eq with hlt | heq
    · exact Nat.le_trans (Nat.le_of_lt (hmono _ _ hlt (le_refl _))) (htop hlen_pos)
    · rw [heq]; exact htop hlen_pos

private theorem walkB81_bounds (N : Nat) (pos : Nat → Nat) (ps : List (Pen P)) (fuel : Nat)
    (hpos : PosValid N ps.length pos) :
    ∀ r ∈ walkB81 pos ps fuel, r.seg.firstPen < r.endVertex ∧ r.endVertex ≤ N := by
  induction fuel generalizing pos ps with
  | zero => intro r hr; simp [walkB81] at hr
  | succ f ih =>
    intro r hr
    unfold walkB81 at hr
    cases hw : winner81 0 0 ps with
    | none =>
      rw [hw] at hr
      cases ho : openRow 0 0 ps with
      | none => simp [ho] at hr
      | some o =>
        simp [ho] at hr
        subst hr
        obtain ⟨_, h3, hle⟩ := openRow_bounds ho
        simp only [rowAt]
        have hpos_len : 0 < ps.length := by omega
        refine ⟨hpos.1 0 o.endVertex (by omega) hle, ?_⟩
        rcases Nat.lt_or_eq_of_le hle with hlt | heq
        · exact Nat.le_trans (Nat.le_of_lt (hpos.1 _ _ hlt (le_refl _))) (hpos.2 hpos_len)
        · rw [heq]; exact hpos.2 hpos_len
    | some w =>
      rw [hw] at hr
      simp only [List.mem_cons] at hr
      obtain ⟨_, hev, h3, h3le, hex_k, hk_le⟩ := winner81_bounds hw
      rcases hr with rfl | htail
      · simp only [rowAt, hev]
        have hpos_len : 0 < ps.length := by omega
        have hws_lt : w.size < ps.length := by omega
        exact ⟨hpos.1 0 w.size (by omega) (Nat.le_of_lt hws_lt),
          Nat.le_trans (Nat.le_of_lt (hpos.1 w.size ps.length hws_lt (le_refl _))) (hpos.2 hpos_len)⟩
      · have hex_drop : w.cut.extra ≤ (ps.drop (w.size + 1)).length := by
          simp only [List.length_drop]; omega
        have hred_len := reduceB_len w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0)
          (ps.drop (w.size + 1)) hex_drop
        simp only [List.length_drop] at hred_len
        have hsum : w.size + (reduceB w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) (ps.drop (w.size + 1))).1.length +
            w.cut.extra + (reduceB w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) (ps.drop (w.size + 1))).2 = ps.length := by
          omega
        have hpos' := shift_valid hpos hsum (j := w.row.confirmIdx.getD 0 - w.cut.extra)
        exact ih _ _ hpos' r htail

/-- C.1 定理一（坐标覆盖非空性）：对任意笔列与任意起点，`ComboHull.traceHull` 产出的每一段
均覆盖非空原始笔子列（`origStart < origEnd ≤ pens.length`），因而实际区间恒存在（`some r`）。 -/
theorem traceHull_bounds (pens : List (Pen P)) (start : Nat) :
    ∀ h ∈ traceHull pens start,
      h.origStart < h.origEnd ∧
      h.origEnd ≤ pens.length ∧
      h.origPens = (pens.drop h.origStart).take (h.origEnd - h.origStart) ∧
      h.origPens ≠ [] ∧
      h.actualRange.isSome = true := by
  have hpos0 : PosValid pens.length (pens.drop start).length (start + ·) := by
    constructor
    · intro u v huv _; dsimp only; omega
    · intro hpos
      dsimp only
      simp only [List.length_drop] at hpos ⊢
      omega
  intro h hh
  unfold traceHull traceB81 at hh
  obtain ⟨r, hr_mem, rfl⟩ := List.mem_map.mp hh
  obtain ⟨hlt, hle⟩ := walkB81_bounds pens.length (start + ·) (pens.drop start) (pens.drop start).length hpos0 r hr_mem
  have hlen_cov : ((pens.drop r.seg.firstPen).take (r.endVertex - r.seg.firstPen)).length =
      r.endVertex - r.seg.firstPen := by
    simp only [List.length_take, List.length_drop]
    omega
  have hne : (pens.drop r.seg.firstPen).take (r.endVertex - r.seg.firstPen) ≠ [] := by
    intro hemp
    rw [hemp] at hlen_cov
    simp at hlen_cov
    omega
  refine ⟨hlt, hle, rfl, hne, ?_⟩
  simp only [attachHull]
  cases hcov : (pens.drop r.seg.firstPen).take (r.endVertex - r.seg.firstPen) with
  | nil => exact absurd hcov hne
  | cons p qs => simp [hullOfPens]

/-- C.1 定理二（每段实际区间等于其覆盖原始笔的实际最高与最低）：
对任意笔列与任意起点，`ComboHull.traceHull` 产出的每一段 `h` 都有 `h.actualRange = some r`，
且 `r.lo` 与 `r.hi` 分别是 `h.origPens` 中所有原始笔低点的精确最小值与高点的精确最大值。 -/
theorem traceHull_actualRange_extrema (pens : List (Pen P)) (start : Nat) :
    ∀ h ∈ traceHull pens start,
      ∃ r : Bar P, h.actualRange = some r ∧
        (∀ q ∈ h.origPens, r.lo ≤ q.range.lo) ∧
        (∃ q ∈ h.origPens, q.range.lo = r.lo) ∧
        (∀ q ∈ h.origPens, q.range.hi ≤ r.hi) ∧
        (∃ q ∈ h.origPens, q.range.hi = r.hi) := by
  intro h hh
  obtain ⟨_, _, _, hne, _⟩ := traceHull_bounds pens start h hh
  unfold traceHull at hh
  obtain ⟨row, _, rfl⟩ := List.mem_map.mp hh
  dsimp only [attachHull] at hne ⊢
  cases hcov : (pens.drop row.seg.firstPen).take (row.endVertex - row.seg.firstPen) with
  | nil => exact absurd hcov hne
  | cons p qs =>
    have hhull : hullOfPens (p :: qs) =
        some (hullInterval p.range (qs.map Pen.range),
          qs.foldl (fun sp q => sp.join q.source) p.source) := rfl
    refine ⟨hullInterval p.range (qs.map Pen.range), by simp [hhull], ?_⟩
    exact hullOfPens_extrema hhull

/-- C.1 推论：`ComboHull.traceHull` 产出的每一段都能转为 `some seg`（`HullRow.toSeg?`），
且 `seg.range` 精确等于该段覆盖原始笔的实际最低点与最高点。 -/
theorem traceHull_toSeg_extrema (pens : List (Pen P)) (start : Nat) :
    ∀ h ∈ traceHull pens start,
      ∃ seg : Seg P, h.toSeg? = some seg ∧
        (∀ q ∈ h.origPens, seg.range.lo ≤ q.range.lo) ∧
        (∃ q ∈ h.origPens, q.range.lo = seg.range.lo) ∧
        (∀ q ∈ h.origPens, q.range.hi ≤ seg.range.hi) ∧
        (∃ q ∈ h.origPens, q.range.hi = seg.range.hi) := by
  intro h hh
  obtain ⟨_, _, _, hne, _⟩ := traceHull_bounds pens start h hh
  unfold traceHull at hh
  obtain ⟨row, _, rfl⟩ := List.mem_map.mp hh
  dsimp only [attachHull] at hne ⊢
  cases hcov : (pens.drop row.seg.firstPen).take (row.endVertex - row.seg.firstPen) with
  | nil => exact absurd hcov hne
  | cons p qs =>
    have hhull : hullOfPens (p :: qs) =
        some (hullInterval p.range (qs.map Pen.range),
          qs.foldl (fun sp q => sp.join q.source) p.source) := rfl
    refine ⟨⟨row.seg.a.dir, hullInterval p.range (qs.map Pen.range),
      qs.foldl (fun sp q => sp.join q.source) p.source⟩, by simp [HullRow.toSeg?, hhull], ?_⟩
    exact hullOfPens_extrema hhull

/-! ## 四、一般下界定理：至多 10 笔时已确认段的实际区间恒等于约化区间 -/

private theorem segmentOfPens_endedBy {i : Nat} {r : Option SegTermKind} {xs : List (Pen P)}
    {s : Segment P} (h : segmentOfPens i r xs = some s) : s.endedBy = r := by
  cases xs with
  | nil => simp [segmentOfPens] at h
  | cons a xs =>
    cases xs with
    | nil => simp [segmentOfPens] at h
    | cons b xs =>
      cases xs with
      | nil => simp [segmentOfPens] at h
      | cons c xs =>
        simp only [segmentOfPens] at h
        split at h
        · cases h; rfl
        · simp at h

private theorem segmentOfPens_hull_eq_toSeg {i : Nat} {r : Option SegTermKind} {xs : List (Pen P)}
    {s : Segment P} (h : segmentOfPens i r xs = some s) :
    (hullOfPens xs).map Prod.fst = some s.toSeg.range := by
  cases xs with
  | nil => simp [segmentOfPens] at h
  | cons a xs =>
    cases xs with
    | nil => simp [segmentOfPens] at h
    | cons b xs =>
      cases xs with
      | nil => simp [segmentOfPens] at h
      | cons c xs =>
        simp only [segmentOfPens] at h
        split at h
        · cases h; rfl
        · simp at h

private theorem openRow_endedBy_none {ps : List (Pen P)} {r : Row P}
    (h : openRow 0 0 ps = some r) : r.seg.endedBy = none := by
  unfold openRow at h
  obtain ⟨n, _, hn_eq⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨s, hs, hr⟩ := Option.map_eq_some_iff.mp hn_eq
  subst r
  exact segmentOfPens_endedBy hs

private theorem mark_zero_or_ge_two {d : Dir} {tip L : P} {i last : Nat} {xs : List (Pen P)}
    (hi : 2 ≤ i) (hlast : last = 0 ∨ 2 ≤ last) :
    FM33.Absorb.mark d tip L i last xs = 0 ∨ 2 ≤ FM33.Absorb.mark d tip L i last xs := by
  induction xs generalizing L i last with
  | nil => exact hlast
  | cons p ps ih =>
    unfold FM33.Absorb.mark
    split
    · split
      · exact hlast
      · split
        · exact ih (by omega) (Or.inr hi)
        · exact ih (by omega) hlast
    · exact ih (by omega) hlast

private theorem breakPure81_after_head_s {d : Dir} {before after : List (Pen P)} {r : SegTermKind}
    (h : FM33.Combo.breakPure81 d before after = some r) :
    ∃ f s t rest, after = f :: s :: t :: rest ∧ s.dir = d := by
  unfold FM33.Combo.breakPure81 at h
  cases hlast : (stdFeatureSeq d (featureSeq d before)).getLast? with
  | none => rw [hlast] at h; simp at h
  | some l =>
    rw [hlast] at h
    cases after with
    | nil => simp at h
    | cons f rest1 =>
      cases rest1 with
      | nil => simp at h
      | cons s rest2 =>
        cases rest2 with
        | nil => simp at h
        | cons t rest3 =>
          dsimp only at h
          split at h
          · simp at h
          · rename_i hcond
            refine ⟨f, s, t, rest3, rfl, ?_⟩
            by_contra hsd
            apply hcond
            simp [hsd]

private theorem sweep_extra_cases (a : Pen P) (xs : List (Pen P)) :
    ((sweep a xs).extra = 0 ∧ (sweep a xs).apply xs = a :: xs) ∨ 2 ≤ (sweep a xs).extra := by
  cases xs with
  | nil => left; simp [sweep, Cut.apply]
  | cons x rest =>
    cases rest with
    | nil => left; simp [sweep, Cut.apply]
    | cons b bs =>
      unfold sweep
      split
      · split
        · right; dsimp only; omega
        · left; simp [Cut.apply]
      · left; simp [Cut.apply]

private theorem edit_extra_cases (j : Nat) (as : List (Pen P)) :
    ((edit j as).2 = 0 ∧ (edit j as).1 = as) ∨ 2 ≤ (edit j as).2 := by
  induction j generalizing as with
  | zero =>
    cases as with
    | nil => left; simp [edit]
    | cons a xs =>
      simp only [edit]
      exact sweep_extra_cases a xs
  | succ j ih =>
    cases as with
    | nil => left; simp [edit]
    | cons a xs =>
      simp only [edit]
      rcases ih xs with ⟨h0, heq⟩ | h2
      · left; exact ⟨h0, by rw [heq]⟩
      · right; exact h2

private theorem atTime81_exact {ps : List (Pen P)} {w : Win P}
    (h : atTime81 0 0 ps = some w) :
    segmentOfPens 0 w.row.seg.endedBy (ps.take w.size) = some w.row.seg ∧
    ((w.cut.extra = 0 ∧ (ps.drop w.size).head? = some w.cut.head) ∨ 2 ≤ w.cut.extra) := by
  unfold atTime81 at h
  cases hhead : ps.head? with
  | none => simp [hhead] at h
  | some a =>
    rw [hhead] at h
    dsimp only [bind, Option.bind] at h
    obtain ⟨n, hn_mem, hn_eq⟩ := List.exists_of_findSome?_eq_some h
    cases hbr : FM33.Combo.breakPure81 a.dir (ps.take n) (ps.drop n) with
    | none => simp [hbr] at hn_eq
    | some r =>
      rw [hbr] at hn_eq; dsimp only at hn_eq
      obtain ⟨f0, s0, t0, rest0, hafter_eq, hs0_dir⟩ := breakPure81_after_head_s hbr
      cases hseg : segmentOfPens 0 (some r) (ps.take n) with
      | none => simp [hseg] at hn_eq
      | some s =>
        rw [hseg] at hn_eq; dsimp only at hn_eq
        have hend : s.endedBy = some r := segmentOfPens_endedBy hseg
        have haf : (ps.drop n).head? = some f0 := by rw [hafter_eq]; rfl
        rw [haf] at hn_eq; dsimp only at hn_eq
        by_cases hr : r = .noGap
        · rw [ite_eq_left hr] at hn_eq
          cases hcut : cutAt a.dir f0 (ps.drop n).tail ((ps.drop n).length - 1) with
          | none => rw [hcut] at hn_eq; simp at hn_eq
          | some c =>
            rw [hcut] at hn_eq
            simp only [Option.some.injEq, pure] at hn_eq
            subst w
            refine ⟨by rw [hend]; exact hseg, ?_⟩
            unfold cutAt at hcut
            dsimp only at hcut
            have htk : ((ps.drop n).tail).take ((ps.drop n).length - 1) =
                s0 :: (t0 :: rest0).take (rest0.length + 1) := by
              rw [hafter_eq]; simp
            have hm : FM33.Absorb.mark a.dir f0.start.pivot.extreme f0.stop.pivot.extreme 1 0
                (((ps.drop n).tail).take ((ps.drop n).length - 1)) = 0 ∨
                2 ≤ FM33.Absorb.mark a.dir f0.start.pivot.extreme f0.stop.pivot.extreme 1 0
                (((ps.drop n).tail).take ((ps.drop n).length - 1)) := by
              rw [htk]
              unfold FM33.Absorb.mark
              rw [ite_eq_right (not_not.mpr hs0_dir)]
              exact mark_zero_or_ge_two (by omega) (Or.inl rfl)
            split at hcut
            · simp at hcut; subst c; left; exact ⟨rfl, haf⟩
            · rename_i hne0
              have hj2 : 2 ≤ FM33.Absorb.mark a.dir f0.start.pivot.extreme f0.stop.pivot.extreme 1 0
                  ((ps.drop (n + 1)).take (ps.length - n - 1)) := by
                have h2' : 2 ≤ FM33.Absorb.mark a.dir f0.start.pivot.extreme f0.stop.pivot.extreme 1 0
                    (((ps.drop n).tail).take ((ps.drop n).length - 1)) :=
                  hm.resolve_left hne0
                simpa [List.tail_drop, List.length_drop] using h2'
              simp only [List.tail_drop, List.length_drop] at hcut
              cases hget : (f0 :: ps.drop (n + 1))[FM33.Absorb.mark a.dir f0.start.pivot.extreme f0.stop.pivot.extreme 1 0
                  ((ps.drop (n + 1)).take (ps.length - n - 1))]? with
              | none => rw [hget] at hcut; simp at hcut
              | some p =>
                rw [hget] at hcut
                dsimp only [bind, Option.bind] at hcut
                cases hsp : FM33.Absorb.splice? f0 p with
                | none => rw [hsp] at hcut; simp at hcut
                | some g =>
                  rw [hsp] at hcut
                  simp at hcut
                  subst c
                  right; exact hj2
        · rw [ite_eq_right hr] at hn_eq
          simp only [Option.some.injEq, pure] at hn_eq
          subst w
          exact ⟨by rw [hend]; exact hseg, Or.inl ⟨rfl, haf⟩⟩

private theorem prefix_take_eq {α : Type _} {pref ps : List α} {n : Nat}
    (hp : pref <+: ps) (hle : n ≤ pref.length) : pref.take n = ps.take n := by
  obtain ⟨suf, rfl⟩ := hp
  rw [List.take_append_of_le_length hle]

private theorem prefix_drop_head_eq {α : Type _} {pref ps : List α} {n : Nat}
    (hp : pref <+: ps) (hlt : n < pref.length) : (pref.drop n).head? = (ps.drop n).head? := by
  obtain ⟨suf, rfl⟩ := hp
  rw [List.drop_append_of_le_length (Nat.le_of_lt hlt)]
  cases h : pref.drop n with
  | nil =>
    have : (pref.drop n).length = 0 := by rw [h]; rfl
    simp at this
    omega
  | cons x xs => simp

private theorem winner81_exact {ps : List (Pen P)} {w : Win P}
    (h : winner81 0 0 ps = some w) :
    segmentOfPens 0 w.row.seg.endedBy (ps.take w.size) = some w.row.seg ∧
    ((w.cut.extra = 0 ∧ w.cut.apply (ps.drop (w.size + 1)) = ps.drop w.size) ∨ 2 ≤ w.cut.extra) := by
  unfold winner81 at h
  obtain ⟨pref, hpref_mem, hpref_eq⟩ := List.exists_of_findSome?_eq_some h
  have hp : pref <+: ps := (List.mem_inits _ _).mp hpref_mem
  obtain ⟨_, _, _, h3le, _, _⟩ := atTime81_bounds hpref_eq
  obtain ⟨hseg, hcut⟩ := atTime81_exact hpref_eq
  rw [prefix_take_eq hp (by omega)] at hseg
  refine ⟨hseg, ?_⟩
  rcases hcut with ⟨h0, hhd⟩ | h2
  · left
    refine ⟨h0, ?_⟩
    rw [prefix_drop_head_eq hp (by omega)] at hhd
    cases hd : ps.drop w.size with
    | nil => rw [hd] at hhd; simp at hhd
    | cons x xs =>
      rw [hd] at hhd
      simp only [List.head?_cons, Option.some.injEq] at hhd
      subst x
      have htail : ps.drop (w.size + 1) = xs := by
        have := congrArg List.tail hd
        simpa [List.tail_drop] using this
      rw [htail]
      simp [Cut.apply, h0]
  · right; exact h2

private theorem walkB81_no_confirmed_of_lt_six {pos : Nat → Nat} {ps : List (Pen P)} {fuel : Nat}
    (hlen : ps.length < 6) :
    ∀ r ∈ walkB81 pos ps fuel, r.seg.endedBy = none := by
  cases fuel with
  | zero => intro r hr; simp [walkB81] at hr
  | succ fuel =>
    intro r hr
    unfold walkB81 at hr
    cases hw : winner81 0 0 ps with
    | some w =>
      obtain ⟨_, _, h3, h3le, _, _⟩ := winner81_bounds hw
      omega
    | none =>
      rw [hw] at hr
      simp only [Option.toList, List.mem_map] at hr
      cases ho : openRow 0 0 ps with
      | none => rw [ho] at hr; simp at hr
      | some o =>
        rw [ho] at hr
        simp only [List.mem_singleton] at hr
        obtain ⟨x, rfl, rfl⟩ := hr
        change x.seg.endedBy = none
        exact openRow_endedBy_none ho

private theorem walkB81_confirmed_eq_orig_of_le_seven {origPens : List (Pen P)} {off fuel : Nat}
    (hlen : (origPens.drop off).length ≤ 7) :
    ∀ r ∈ walkB81 (off + ·) (origPens.drop off) fuel,
      r.seg.endedBy.isSome = true →
      (hullOfPens ((origPens.drop r.seg.firstPen).take (r.endVertex - r.seg.firstPen))).map Prod.fst =
        some r.seg.toSeg.range := by
  cases fuel with
  | zero => intro r hr; simp [walkB81] at hr
  | succ fuel =>
    intro r hr hconf
    unfold walkB81 at hr
    cases hw : winner81 0 0 (origPens.drop off) with
    | none =>
      rw [hw] at hr
      cases ho : openRow 0 0 (origPens.drop off) with
      | none => rw [ho] at hr; simp at hr
      | some o =>
        rw [ho] at hr
        simp only [Option.toList, List.map_cons, List.map_nil, List.mem_singleton] at hr
        subst r
        have hnone := openRow_endedBy_none ho
        simp [rowAt, hnone] at hconf
    | some w =>
      rw [hw] at hr
      obtain ⟨_, hev, h3, h3le, hex, hci_le⟩ := winner81_bounds hw
      obtain ⟨hseg, _⟩ := winner81_exact hw
      simp only [List.mem_cons] at hr
      rcases hr with rfl | htail
      · have hrange : (rowAt (off + ·) w.row).seg.toSeg.range = w.row.seg.toSeg.range := rfl
        rw [hrange]
        simp only [rowAt, hev, Nat.add_zero, Nat.add_sub_cancel_left]
        exact segmentOfPens_hull_eq_toSeg hseg
      · have hex_le : w.cut.extra ≤ ((origPens.drop off).drop (w.size + 1)).length := by
          simp only [List.length_drop] at hci_le ⊢; omega
        have hrb := reduceB_len w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0)
            ((origPens.drop off).drop (w.size + 1)) hex_le
        simp only [List.length_drop] at hrb h3le hlen
        have hqlen : (reduceB w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0)
            ((origPens.drop off).drop (w.size + 1))).1.length < 6 := by omega
        have hnone := walkB81_no_confirmed_of_lt_six hqlen r htail
        simp [hnone] at hconf

private theorem walkB81_confirmed_eq_orig_of_le_ten {origPens : List (Pen P)} {off fuel : Nat}
    (hlen : (origPens.drop off).length ≤ 10) :
    ∀ r ∈ walkB81 (off + ·) (origPens.drop off) fuel,
      r.seg.endedBy.isSome = true →
      (hullOfPens ((origPens.drop r.seg.firstPen).take (r.endVertex - r.seg.firstPen))).map Prod.fst =
        some r.seg.toSeg.range := by
  cases fuel with
  | zero => intro r hr; simp [walkB81] at hr
  | succ fuel =>
    intro r hr hconf
    unfold walkB81 at hr
    cases hw : winner81 0 0 (origPens.drop off) with
    | none =>
      rw [hw] at hr
      cases ho : openRow 0 0 (origPens.drop off) with
      | none => rw [ho] at hr; simp at hr
      | some o =>
        rw [ho] at hr
        simp only [Option.toList, List.map_cons, List.map_nil, List.mem_singleton] at hr
        subst r
        have hnone := openRow_endedBy_none ho
        simp [rowAt, hnone] at hconf
    | some w =>
      rw [hw] at hr
      obtain ⟨_, hev, h3, h3le, hex, hci_le⟩ := winner81_bounds hw
      obtain ⟨hseg, hcut⟩ := winner81_exact hw
      simp only [List.mem_cons] at hr
      rcases hr with rfl | htail
      · have hrange : (rowAt (off + ·) w.row).seg.toSeg.range = w.row.seg.toSeg.range := rfl
        rw [hrange]
        simp only [rowAt, hev, Nat.add_zero, Nat.add_sub_cancel_left]
        exact segmentOfPens_hull_eq_toSeg hseg
      · have hex_le : w.cut.extra ≤ ((origPens.drop off).drop (w.size + 1)).length := by
          simp only [List.length_drop] at hci_le ⊢; omega
        have hrb := reduceB_len w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0)
            ((origPens.drop off).drop (w.size + 1)) hex_le
        simp only [List.length_drop] at hrb h3le hlen
        rcases hcut with ⟨he0, happ⟩ | he2
        · have hsw : ((reduceB w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0)
              ((origPens.drop off).drop (w.size + 1))).2 = 0 ∧
              (reduceB w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0)
              ((origPens.drop off).drop (w.size + 1))).1 = (origPens.drop off).drop w.size) ∨
              2 ≤ (reduceB w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0)
              ((origPens.drop off).drop (w.size + 1))).2 := by
            unfold reduceB
            split
            · rw [happ]
              exact edit_extra_cases (w.row.confirmIdx.getD 0 - w.cut.extra) ((origPens.drop off).drop w.size)
            · left; exact ⟨rfl, happ⟩
          rcases hsw with ⟨hh0, hqeq⟩ | hh2
          · have hshift : shift (off + ·) w.size w.cut.extra (w.row.confirmIdx.getD 0 - w.cut.extra)
                (reduceB w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0)
                ((origPens.drop off).drop (w.size + 1))).2 = ((off + w.size) + ·) := by
              funext v
              rw [hh0]
              simp [shift, he0, Nat.add_assoc]
            have hdrop : (origPens.drop off).drop w.size = origPens.drop (off + w.size) := by
              rw [List.drop_drop]
            rw [hshift, hqeq, hdrop] at htail
            have hlen7 : (origPens.drop (off + w.size)).length ≤ 7 := by
              simp only [List.length_drop]; omega
            exact walkB81_confirmed_eq_orig_of_le_seven hlen7 r htail hconf
          · have hqlen : (reduceB w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0)
                ((origPens.drop off).drop (w.size + 1))).1.length < 6 := by omega
            have hnone := walkB81_no_confirmed_of_lt_six hqlen r htail
            simp [hnone] at hconf
        · have hqlen : (reduceB w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0)
              ((origPens.drop off).drop (w.size + 1))).1.length < 6 := by omega
          have hnone := walkB81_no_confirmed_of_lt_six hqlen r htail
          simp [hnone] at hconf

/-- C.4 一般下界定理：对任意线性序价位 `P` 与任意满足 `(pens.drop start).length ≤ 10` 的笔列
（无需价格范围限制，也无需交替假设），`ComboHull.traceHull pens start` 产出的每一条已确认段
（`h.row.seg.endedBy.isSome = true`）都有 `h.actualRange = some h.row.seg.toSeg.range`。
因此已确认段出现「约化区间 ≠ 实际区间」的理论绝对最短笔数为 11 笔（3 笔前段 + 含并入的 5 笔中段 + 3 笔确认尾）。 -/
theorem traceHull_confirmed_eq_reduced_of_le_ten (pens : List (Pen P)) (start : Nat)
    (hlen : (pens.drop start).length ≤ 10) :
    ∀ h ∈ traceHull pens start,
      h.row.seg.endedBy.isSome = true →
      h.actualRange = some h.row.seg.toSeg.range := by
  intro h hh hconf
  unfold traceHull traceB81 at hh
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hh
  exact walkB81_confirmed_eq_orig_of_le_ten hlen r hr hconf

#print axioms sizes_mem_bounds
#print axioms segmentOfPens_firstPen
#print axioms openRow_bounds
#print axioms breakPure81_after_len
#print axioms cutAt_extra_le
#print axioms atTime81_bounds
#print axioms winner81_bounds
#print axioms sweep_len
#print axioms edit_len
#print axioms reduceB_len
#print axioms shift_valid
#print axioms walkB81_bounds
#print axioms segmentOfPens_endedBy
#print axioms segmentOfPens_hull_eq_toSeg
#print axioms openRow_endedBy_none
#print axioms mark_zero_or_ge_two
#print axioms breakPure81_after_head_s
#print axioms sweep_extra_cases
#print axioms edit_extra_cases
#print axioms atTime81_exact
#print axioms prefix_take_eq
#print axioms prefix_drop_head_eq
#print axioms winner81_exact
#print axioms walkB81_no_confirmed_of_lt_six
#print axioms walkB81_confirmed_eq_orig_of_le_seven
#print axioms walkB81_confirmed_eq_orig_of_le_ten

end FM33.ComboHull
