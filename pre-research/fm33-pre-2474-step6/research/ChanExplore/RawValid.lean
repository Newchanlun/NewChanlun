import ChanExplore.Candidates2474
import ChanExplore.ComboVariants
import ChanExplore.ComboWellFormed

namespace FM33.Step4

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open FM33 (links)
open FM33.Table2474 (SegRow projSegs projRows)
open FM33.Absorb (Cut Row Win sizes cutAt openRow)
open FM33.Combo.WellFormed (cutAt_bounds cutAt_even_chain)
variable {P : Type _} [LinearOrder P]

/-- 由原始笔列取半开区间 `[s, e)` 覆盖的原始笔切片。 -/
def rawSlice (pens : List (Pen P)) (s e : Nat) : List (Pen P) :=
  (pens.drop s).take (e - s)

/-- 单条输出段记录的原始笔切片是否不越界且通过主干 `segmentOfPens`
（含至少三笔、奇数笔、原始前三笔有公共交、相邻交替共端、顶高于底全部条件）。 -/
def RawSegValid (pens : List (Pen P)) (r : SegRow) : Prop :=
  r.1 < r.2.1 ∧ r.2.1 ≤ pens.length ∧
    (segmentOfPens r.1 r.2.2 (rawSlice pens r.1 r.2.1)).isSome = true

instance (pens : List (Pen P)) (r : SegRow) : Decidable (RawSegValid pens r) := by
  unfold RawSegValid
  infer_instance

/-- 性质 `RawValid`：输出的每条已确认段，其覆盖的原始笔切片都能通过主干 `segmentOfPens`。 -/
def RawValid (pens : List (Pen P)) (rs : List SegRow) : Prop :=
  ∀ r ∈ rs, r.2.2.isSome = true → RawSegValid pens r

/-- 加强版 `RawValidAll`：含未完成末段在内的每一条输出段都满足 `RawSegValid`。 -/
def RawValidAll (pens : List (Pen P)) (rs : List SegRow) : Prop :=
  ∀ r ∈ rs, RawSegValid pens r

theorem rawValid_of_rawValidAll {pens : List (Pen P)} {rs : List SegRow}
    (h : RawValidAll pens rs) : RawValid pens rs :=
  fun r hr _ => h r hr

/-! ## 一、`segmentOfPens` 基础分解引理 -/

theorem segmentOfPens_spec {i : Nat} {r : Option SegTermKind} {xs : List (Pen P)} {s : Segment P}
    (h : segmentOfPens i r xs = some s) :
    xs = s.a :: s.b :: s.c :: s.more ∧ s.firstPen = i ∧ s.endedBy = r := by
  cases xs with
  | nil => simp [segmentOfPens] at h
  | cons a xs =>
    cases xs with
    | nil => simp [segmentOfPens] at h
    | cons b xs =>
      cases xs with
      | nil => simp [segmentOfPens] at h
      | cons c more =>
        simp only [segmentOfPens] at h
        split at h
        · cases h; exact ⟨rfl, rfl, rfl⟩
        · simp at h

theorem segmentOfPens_len {i : Nat} {r : Option SegTermKind} {xs : List (Pen P)} {s : Segment P}
    (h : segmentOfPens i r xs = some s) :
    3 + s.more.length = xs.length := by
  have h1 := (segmentOfPens_spec h).1
  have h2 := congrArg List.length h1
  simp at h2
  omega

theorem rawSegValid_of_segmentOfPens_take {pens : List (Pen P)} {i len : Nat}
    {r : Option SegTermKind} {s : Segment P}
    (h : segmentOfPens i r ((pens.drop i).take len) = some s) :
    RawSegValid pens (s.firstPen, s.firstPen + 3 + s.more.length, s.endedBy) := by
  obtain ⟨_, hfp, hend⟩ := segmentOfPens_spec h
  have hlen := segmentOfPens_len h
  have htake_len : ((pens.drop i).take len).length = min len (pens.length - i) := by
    simp [List.length_take, List.length_drop]
  have hge3 : 3 ≤ min len (pens.length - i) := by omega
  have hle_rem : 3 + s.more.length ≤ pens.length - i := by omega
  have hslice_eq : rawSlice pens s.firstPen (s.firstPen + 3 + s.more.length) =
      (pens.drop i).take len := by
    unfold rawSlice
    rw [hfp, show i + 3 + s.more.length - i = 3 + s.more.length by omega]
    by_cases hle : len ≤ pens.length - i
    · have : len = 3 + s.more.length := by omega
      rw [this]
    · have h1 : (pens.drop i).take len = pens.drop i :=
        List.take_of_length_le (by simp [List.length_drop]; omega)
      have h2 : (pens.drop i).take (3 + s.more.length) = pens.drop i :=
        List.take_of_length_le (by simp [List.length_drop]; omega)
      rw [h1, h2]
  refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩
  dsimp only
  rw [hslice_eq, hfp, hend, h]
  rfl

/-! ## 二、现行主线（候选 1 与任意 `SegRuleConfig`）恒满足 `RawValidAll` 与 `RawValid` -/

private theorem nextSegment_rawSegValid (cfg : SegRuleConfig) (pens : List (Pen P)) (i : Nat)
    {s : Segment P} (h : nextSegment cfg i (pens.drop i) = some s) :
    RawSegValid pens (s.firstPen, s.firstPen + 3 + s.more.length, s.endedBy) ∧
    s.firstPen = i := by
  unfold nextSegment at h
  cases hdrop : pens.drop i with
  | nil => rw [hdrop] at h; simp at h
  | cons p ps =>
    rw [hdrop] at h
    dsimp only [Option.orElse] at h
    split at h
    · rename_i s' hconf_def
      cases h
      obtain ⟨n, _, hn⟩ := List.exists_of_findSome?_eq_some hconf_def
      split at hn
      · simp at hn
      · cases hbr : segmentBreak cfg p.dir ((p :: ps).take n) ((p :: ps).drop n) with
        | none => simp [hbr] at hn
        | some r =>
          rw [hbr] at hn
          have hseg : segmentOfPens i (some r) ((pens.drop i).take n) = some s := by
            rwa [hdrop]
          exact ⟨rawSegValid_of_segmentOfPens_take hseg, (segmentOfPens_spec hseg).2.1⟩
    · obtain ⟨n, _, hn⟩ := List.exists_of_findSome?_eq_some h
      have hseg : segmentOfPens i none ((pens.drop i).take n) = some s := by
        rwa [hdrop]
      exact ⟨rawSegValid_of_segmentOfPens_take hseg, (segmentOfPens_spec hseg).2.1⟩

private theorem segmentTrace_walk_rawValidAll (cfg : SegRuleConfig) (pens : List (Pen P))
    (i fuel : Nat) :
    RawValidAll pens (projSegs (segmentTrace.walk cfg i (pens.drop i) fuel)) := by
  induction fuel generalizing i with
  | zero =>
    intro r hr
    simp [segmentTrace.walk, projSegs] at hr
  | succ f ih =>
    intro r hr
    unfold segmentTrace.walk at hr
    cases hnext : nextSegment cfg i (pens.drop i) with
    | none => simp [hnext, projSegs] at hr
    | some s =>
      rw [hnext] at hr
      obtain ⟨hvalid, _⟩ := nextSegment_rawSegValid cfg pens i hnext
      dsimp only at hr
      by_cases hend : s.endedBy.isSome = true
      · rw [ite_eq_left hend] at hr
        simp only [projSegs, List.map_cons, List.mem_cons] at hr
        rcases hr with rfl | htail
        · exact hvalid
        · have hdrop2 : (pens.drop i).drop (3 + s.more.length) = pens.drop (i + (3 + s.more.length)) := by
            rw [List.drop_drop, Nat.add_comm]
          rw [hdrop2] at htail
          exact ih (i + (3 + s.more.length)) r htail
      · rw [ite_eq_right hend] at hr
        simp only [projSegs, List.map_cons, List.map_nil, List.mem_singleton] at hr
        subst r
        exact hvalid

/-- A 项定理（现行主线）：对任意配置 `cfg`、任意笔列 `pens` 与任意起点 `start`，
`segmentTrace cfg pens start` 的全部输出段（含未完成末段）均通过主干 `segmentOfPens`。 -/
theorem segmentTrace_rawValidAll (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat) :
    RawValidAll pens (projSegs (segmentTrace cfg pens start)) :=
  segmentTrace_walk_rawValidAll cfg pens start (pens.drop start).length

/-- A 项定理（现行主线 C1，`RawValid`）。 -/
theorem main_rawValid (pens : List (Pen P)) (start : Nat) :
    RawValid pens (FM33.Table2474.runC1 pens start) :=
  rawValid_of_rawValidAll (segmentTrace_rawValidAll .main pens start)

/-! ## 三、旧教义（含对照臂 8b 与 8）恒满足 `RawValidAll` 与 `RawValid` -/

private theorem oldDoctrine_scanOneLoop_rawSegValid (cfg : FM33.OldDoctrine.OldDoctrineConfig)
    (pens : List (Pen P)) (segStart cursor : Nat) (st : FM33.OldDoctrine.FirstState P)
    (xs : List (Pen P)) {s : Segment P} {k : Nat}
    (h : FM33.OldDoctrine.scanOneLoop cfg pens segStart cursor st xs = some (s, k)) :
    RawSegValid pens (s.firstPen, s.firstPen + 3 + s.more.length, s.endedBy) := by
  induction xs generalizing cursor st with
  | nil => simp [FM33.OldDoctrine.scanOneLoop] at h
  | cons p ps ih =>
    unfold FM33.OldDoctrine.scanOneLoop at h
    split at h
    · exact ih _ _ h
    · dsimp only at h
      cases hhit : (FM33.OldDoctrine.scanTrigger cfg pens
          (FM33.OldDoctrine.appendFeature st cursor p)).1 with
      | none =>
        rw [hhit] at h
        exact ih _ _ h
      | some hit =>
        rw [hhit] at h
        dsimp only at h
        split at h
        · cases hseg : segmentOfPens segStart (some hit.2)
              ((pens.drop segStart).take (hit.1 - segStart)) with
          | none =>
            rw [hseg] at h
            exact ih _ _ h
          | some seg =>
            rw [hseg] at h
            cases h
            exact rawSegValid_of_segmentOfPens_take hseg
        · exact ih _ _ h

private theorem oldDoctrine_scanOne_rawSegValid (cfg : FM33.OldDoctrine.OldDoctrineConfig)
    (pens : List (Pen P)) (segStart : Nat) {s : Segment P} {k : Nat}
    (h : FM33.OldDoctrine.scanOne cfg pens segStart = some (s, k)) :
    RawSegValid pens (s.firstPen, s.firstPen + 3 + s.more.length, s.endedBy) := by
  unfold FM33.OldDoctrine.scanOne at h
  cases hdrop : pens.drop segStart with
  | nil => rw [hdrop] at h; simp at h
  | cons p ps =>
    rw [hdrop] at h
    exact oldDoctrine_scanOneLoop_rawSegValid cfg pens segStart segStart
      (FM33.OldDoctrine.FirstState.init p.dir) (p :: ps) h

private theorem oldDoctrine_openTail_rawSegValid (pens : List (Pen P)) (segStart : Nat)
    {s : Segment P} (h : FM33.OldDoctrine.openTail segStart (pens.drop segStart) = some s) :
    RawSegValid pens (s.firstPen, s.firstPen + 3 + s.more.length, s.endedBy) := by
  unfold FM33.OldDoctrine.openTail at h
  obtain ⟨n, _, hn⟩ := List.exists_of_findSome?_eq_some h
  exact rawSegValid_of_segmentOfPens_take hn

private theorem oldDoctrine_walk_rawValidAll (cfg : FM33.OldDoctrine.OldDoctrineConfig)
    (includeOpen : Bool) (pens : List (Pen P)) (segStart fuel : Nat) :
    RawValidAll pens (projSegs (FM33.OldDoctrine.walk cfg includeOpen pens segStart fuel)) := by
  induction fuel generalizing segStart with
  | zero =>
    intro r hr
    simp [FM33.OldDoctrine.walk, projSegs] at hr
  | succ f ih =>
    intro r hr
    unfold FM33.OldDoctrine.walk at hr
    cases hscan : FM33.OldDoctrine.scanOne cfg pens segStart with
    | some pair =>
      rw [hscan] at hr
      simp only [projSegs, List.map_cons, List.mem_cons] at hr
      rcases hr with rfl | htail
      · exact oldDoctrine_scanOne_rawSegValid cfg pens segStart hscan
      · exact ih pair.2 r htail
    | none =>
      rw [hscan] at hr
      cases includeOpen with
      | false => simp [projSegs] at hr
      | true =>
        cases ho : FM33.OldDoctrine.openTail segStart (pens.drop segStart) with
        | none => simp [ho, projSegs] at hr
        | some s =>
          simp [ho, projSegs] at hr
          subst r
          exact oldDoctrine_openTail_rawSegValid pens segStart ho

/-- A 项定理（旧教义全配置）：对任意 `cfg`、任意笔列 `pens` 与任意起点 `start`，
`OldDoctrine.trace cfg pens start` 的全部输出段（含未完成末段）均通过主干 `segmentOfPens`。 -/
theorem oldDoctrine_rawValidAll (cfg : FM33.OldDoctrine.OldDoctrineConfig)
    (pens : List (Pen P)) (start : Nat) :
    RawValidAll pens (projSegs (FM33.OldDoctrine.trace cfg pens start)) :=
  oldDoctrine_walk_rawValidAll cfg true pens start pens.length

/-- A 项定理（旧教义对照臂 8b，`RawValid`）。 -/
theorem oldDoctrine_8b_rawValid (pens : List (Pen P)) (start : Nat) :
    RawValid pens (FM33.Table2474.runC8b pens start) :=
  rawValid_of_rawValidAll (oldDoctrine_rawValidAll .noGapClosure pens start)

/-! ## 四、C 项成因一般定理：仅首笔并入（无确认笔并入 `sweep`）在共端链上恒满足 `RawValidAll` -/

/-- 原始前三笔有公共交谓词。 -/
def RawStartOverlap (pens : List (Pen P)) (i : Nat) : Prop :=
  ∃ a b c rest, pens.drop i = a :: b :: c :: rest ∧ overlapsList a.range [b.range, c.range]

theorem segmentOfPens_raw_of_parts {pens : List (Pen P)} {s e : Nat}
    {reason : Option SegTermKind}
    (ch : pens.IsChain links)
    (hge3 : s + 3 ≤ e)
    (hle : e ≤ pens.length)
    (hodd : (e - s) % 2 = 1)
    (hov : RawStartOverlap pens s)
    (hfwd : ∀ p0 pLast, pens[s]? = some p0 → pens[e - 1]? = some pLast →
      advances p0.dir p0.start.pivot.extreme pLast.stop.pivot.extreme = true) :
    RawSegValid pens (s, e, reason) := by
  obtain ⟨a, b, c, rest, hdrop, hcomm⟩ := hov
  have hlen_slice : (rawSlice pens s e).length = e - s := by
    unfold rawSlice
    simp only [List.length_take, List.length_drop]
    omega
  have hslice_eq : rawSlice pens s e = a :: b :: c :: rest.take (e - s - 3) := by
    unfold rawSlice
    rw [hdrop]
    have h1 : e - s = ((e - s - 3) + 2) + 1 := by omega
    have h2 : (e - s - 3) + 2 = ((e - s - 3) + 1) + 1 := by omega
    conv_lhs => rw [h1, List.take_succ_cons, h2, List.take_succ_cons, List.take_succ_cons]
  have hmore_len : (rest.take (e - s - 3)).length = e - s - 3 := by
    have := congrArg List.length hslice_eq
    simp only [List.length_cons, hlen_slice] at this
    omega
  have heven : (rest.take (e - s - 3)).length % 2 = 0 := by omega
  have hchain : (a :: b :: c :: rest.take (e - s - 3)).IsChain
      (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) := by
    have hch_slice : (rawSlice pens s e).IsChain links := (ch.drop s).take (e - s)
    rw [hslice_eq] at hch_slice
    exact hch_slice.imp fun {x y} hxy => ⟨FM33.Absorb.dir_next hxy, hxy⟩
  have hp0 : pens[s]? = some a := by
    have hlt : s < pens.length := by omega
    have hd : pens.drop s = pens[s] :: pens.drop (s + 1) := List.drop_eq_getElem_cons hlt
    rw [hdrop] at hd
    have ha : a = pens[s] := (List.cons.inj hd).1
    rw [ha, List.getElem?_eq_getElem hlt]
  have hlast_opt : pens[e - 1]? = some ((c :: rest.take (e - s - 3)).getLast (by simp)) := by
    have h1 : (a :: b :: c :: rest.take (e - s - 3)).getLast (by simp) =
        (c :: rest.take (e - s - 3)).getLast (by simp) := rfl
    rw [← h1, List.getLast_eq_getElem]
    have hidx : (a :: b :: c :: rest.take (e - s - 3)).length - 1 = e - s - 1 := by
      simp only [List.length_cons, hmore_len]; omega
    have hget_raw : (rawSlice pens s e)[e - s - 1]? =
        some ((a :: b :: c :: rest.take (e - s - 3))[(a :: b :: c :: rest.take (e - s - 3)).length - 1]'(by simp)) := by
      rw [hslice_eq]
      rw [← hidx]
      exact List.getElem?_eq_getElem (by simp)
    rw [← hget_raw]
    unfold rawSlice
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    congr 1; omega
  have hf : advances a.dir a.start.pivot.extreme
      ((c :: rest.take (e - s - 3)).getLast (by simp)).stop.pivot.extreme = true :=
    hfwd a _ hp0 hlast_opt
  refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩
  dsimp only
  rw [hslice_eq]
  simp only [segmentOfPens]
  rw [dite_eq_left ⟨hcomm, heven, hchain, hf⟩]
  rfl

private theorem seg_head_last_of_take {ps : List (Pen P)} {i n : Nat} {r : Option SegTermKind}
    {s : Segment P} (hseg : segmentOfPens i r (ps.take n) = some s) (hn : n ≤ ps.length) :
    ps[0]? = some s.a ∧ ps[n - 1]? = some ((s.c :: s.more).getLast (by simp)) := by
  obtain ⟨htk, _, _⟩ := segmentOfPens_spec hseg
  have hlen_tk : (ps.take n).length = n := List.length_take_of_le hn
  have hn3 : 3 ≤ n := by
    have := congrArg List.length htk
    simp [hlen_tk] at this; omega
  constructor
  · have h0 : (ps.take n)[0]? = some s.a := by rw [htk]; rfl
    rwa [List.getElem?_take_of_lt (by omega)] at h0
  · have h1 : (s.a :: s.b :: s.c :: s.more).getLast (by simp) = (s.c :: s.more).getLast (by simp) := rfl
    rw [← h1, List.getLast_eq_getElem]
    have hidx : (s.a :: s.b :: s.c :: s.more).length - 1 = n - 1 := by
      have := congrArg List.length htk; rw [hlen_tk] at this; omega
    have hget : (ps.take n)[n - 1]? = some ((s.a :: s.b :: s.c :: s.more)[(s.a :: s.b :: s.c :: s.more).length - 1]'(by simp)) := by
      rw [htk]
      rw [← hidx]
      exact List.getElem?_eq_getElem (by simp)
    rwa [List.getElem?_take_of_lt (by omega)] at hget

private theorem atTime_m4a_props {ps : List (Pen P)} {i carry : Nat} {w : Win P}
    (hat : FM33.Absorb.atTime i carry ps = some w) :
    3 ≤ w.size ∧ w.size % 2 = 1 ∧ w.size + 3 ≤ ps.length ∧
    w.row.seg.firstPen = i ∧ w.row.endVertex = i + carry + w.size ∧
    segmentOfPens i w.row.seg.endedBy (ps.take w.size) = some w.row.seg ∧
    ∃ (a f s t : Pen P) (rest : List (Pen P)) (k : Nat),
      ps.head? = some a ∧
      ps[0]? = some w.row.seg.a ∧
      ps[w.size - 1]? = some ((w.row.seg.c :: w.row.seg.more).getLast (by simp)) ∧
      ps.drop w.size = f :: s :: t :: rest ∧
      f.dir ≠ a.dir ∧
      overlapsList f.range [s.range, t.range] ∧
      k = ps.length - w.size - 1 ∧
      w.cut.head.start = f.start ∧
      ((w.row.seg.endedBy = some .noGap ∧ w.cut.extra ≤ k ∧
          cutAt a.dir f (ps.drop (w.size + 1)) k = some w.cut) ∨
       (w.row.seg.endedBy ≠ some .noGap ∧ w.cut = ⟨f, 0⟩)) := by
  unfold FM33.Absorb.atTime at hat
  simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure] at hat
  obtain ⟨a, hhead, hfind⟩ := hat
  obtain ⟨n, hn_mem, hcand⟩ := List.exists_of_findSome?_eq_some hfind
  simp only [sizes, List.mem_map, List.mem_range] at hn_mem
  obtain ⟨m, hm_lt, rfl⟩ := hn_mem
  set n := 3 + 2 * m
  simp only [Option.bind_eq_some_iff] at hcand
  obtain ⟨r, hbrk, seg, hseg, f, haf, hcut_all⟩ := hcand
  set k := (ps.drop n).length - 1
  obtain ⟨_, hfp, hend⟩ := segmentOfPens_spec hseg
  have hbrk_copy := hbrk
  unfold FM33.Absorb.breakPure at hbrk_copy
  cases hlast : (stdFeatureSeq a.dir (featureSeq a.dir (ps.take n))).getLast? with
  | none => simp [hlast] at hbrk_copy
  | some l =>
    rw [hlast] at hbrk_copy
    cases hdrop : ps.drop n with
    | nil => simp [hdrop] at hbrk_copy
    | cons f' r1 =>
      rw [hdrop] at haf; cases haf
      cases r1 with
      | nil => simp [hdrop] at hbrk_copy
      | cons s0 r2 =>
        cases r2 with
        | nil => simp [hdrop] at hbrk_copy
        | cons t0 rest =>
          rw [hdrop] at hbrk_copy
          dsimp only at hbrk_copy
          by_cases hg1 : (f.dir = a.dir || s0.dir ≠ a.dir || t0.dir = a.dir ||
              !decide (overlapsList f.range [s0.range, t0.range])) = true
          · rw [ite_eq_left hg1] at hbrk_copy; contradiction
          have hf_dir : f.dir ≠ a.dir := by intro heq; apply hg1; simp [heq]
          have hov : overlapsList f.range [s0.range, t0.range] := by
            by_contra hno
            apply hg1
            simp only [decide_eq_false hno, Bool.not_false, Bool.or_true]
          have hlen_drop : (ps.drop n).length = rest.length + 3 := by rw [hdrop]; simp
          have hn3 : n + 3 ≤ ps.length := by simp [List.length_drop] at hlen_drop; omega
          obtain ⟨h0, hlast_seg⟩ := seg_head_last_of_take hseg (by omega)
          have htail_eq : (ps.drop n).tail = ps.drop (n + 1) := List.tail_drop
          have hk_eq : k = ps.length - n - 1 := by simp [k, List.length_drop]
          by_cases hr_ng : r = .noGap
          · subst hr_ng
            rw [ite_eq_left rfl] at hcut_all
            simp only [Option.bind_eq_some_iff] at hcut_all
            obtain ⟨c, hc, hw⟩ := hcut_all
            cases hw
            rw [htail_eq] at hc
            obtain ⟨hcle, _, hst, _⟩ := cutAt_bounds a.dir f (ps.drop (n + 1)) k c hc
            refine ⟨by dsimp; omega, by dsimp; omega, hn3, hfp, by simp, by rw [hend]; exact hseg,
              a, f, s0, t0, rest, k, hhead, h0, hlast_seg, hdrop, hf_dir, hov, hk_eq, hst,
              Or.inl ⟨hend, hcle, hc⟩⟩
          · rw [ite_eq_right hr_ng] at hcut_all
            simp only [Option.bind_eq_some_iff] at hcut_all
            obtain ⟨c, hc, hw⟩ := hcut_all
            cases hc; cases hw
            refine ⟨by dsimp; omega, by dsimp; omega, hn3, hfp, by simp, by rw [hend]; exact hseg,
              a, f, s0, t0, rest, k, hhead, h0, hlast_seg, hdrop, hf_dir, hov, hk_eq, rfl,
              Or.inr ⟨by intro h; exact hr_ng (Option.some.inj (hend.symm.trans h)), rfl⟩⟩

private theorem winner_m4a_props {ps : List (Pen P)} {i carry : Nat} {w : Win P}
    (hw : FM33.Absorb.winner i carry ps = some w) :
    3 ≤ w.size ∧ w.size % 2 = 1 ∧ w.size + 3 ≤ ps.length ∧
    w.row.seg.firstPen = i ∧ w.row.endVertex = i + carry + w.size ∧
    segmentOfPens i w.row.seg.endedBy (ps.take w.size) = some w.row.seg ∧
    ∃ (a f s t : Pen P) (rest : List (Pen P)) (k : Nat),
      ps.head? = some a ∧
      ps[0]? = some w.row.seg.a ∧
      ps[w.size - 1]? = some ((w.row.seg.c :: w.row.seg.more).getLast (by simp)) ∧
      ps.drop w.size = f :: s :: t :: rest ∧
      f.dir ≠ a.dir ∧
      overlapsList f.range [s.range, t.range] ∧
      k ≤ ps.length - w.size - 1 ∧
      w.cut.head.start = f.start ∧
      ((w.row.seg.endedBy = some .noGap ∧ w.cut.extra ≤ k ∧
          cutAt a.dir f (ps.drop (w.size + 1)) k = some w.cut) ∨
       (w.row.seg.endedBy ≠ some .noGap ∧ w.cut = ⟨f, 0⟩)) := by
  obtain ⟨t, ht_le, hat, _⟩ := (FM33.Stable.inits_clock ps (FM33.Absorb.atTime i carry) w).mp hw
  obtain ⟨h3, hodd, hn3, hfp, hev, hseg, a, f, s0, t0, rest, k, hhead, h0, hlast_seg, hdrop_t,
    hf_dir, hov, hkeq, hst, hcut⟩ := atTime_m4a_props hat
  have ht_len : (ps.take t).length = t := List.length_take_of_le ht_le
  have hwt_le : w.size ≤ t := by omega
  have htk_eq : (ps.take t).take w.size = ps.take w.size := by
    rw [List.take_take, Nat.min_eq_left hwt_le]
  rw [htk_eq] at hseg
  have hps0 : ps[0]? = some w.row.seg.a := by
    rwa [List.getElem?_take_of_lt (by omega)] at h0
  have hps_head : ps.head? = some a := by
    have : (ps.take t)[0]? = some a := by simpa [List.head?_eq_getElem?] using hhead
    rw [List.getElem?_take_of_lt (by omega)] at this
    simpa [List.head?_eq_getElem?] using this
  have hps_last : ps[w.size - 1]? = some ((w.row.seg.c :: w.row.seg.more).getLast (by simp)) := by
    rwa [List.getElem?_take_of_lt (by omega)] at hlast_seg
  have hdrop_ps : ∃ rest', ps.drop w.size = f :: s0 :: t0 :: rest' := by
    have hpre : (ps.take t).drop w.size <+: ps.drop w.size := (List.take_prefix t ps).drop w.size
    rw [hdrop_t] at hpre
    obtain ⟨z, hz⟩ := hpre
    exact ⟨rest ++ z, by simpa [List.cons_append] using hz.symm⟩
  obtain ⟨rest', hdrop_ps'⟩ := hdrop_ps
  have htail_take : (ps.take t).drop (w.size + 1) = (ps.drop (w.size + 1)).take k := by
    rw [List.drop_take]; congr 1; omega
  refine ⟨h3, hodd, by omega, hfp, hev, hseg, a, f, s0, t0, rest', k, hps_head, hps0, hps_last,
    hdrop_ps', hf_dir, hov, by omega, hst, ?_⟩
  rcases hcut with ⟨hng, hcle, hct⟩ | hother
  · left
    refine ⟨hng, hcle, ?_⟩
    exact FM33.Absorb.B.cutAt_take_eq a.dir f (ps.drop (w.size + 1)) k w.cut (htail_take ▸ hct)
  · right; exact hother

private theorem openRow_m4a_props {ps : List (Pen P)} {i carry : Nat} {r : Row P}
    (ho : openRow i carry ps = some r) :
    ∃ n, 3 ≤ n ∧ n % 2 = 1 ∧ n ≤ ps.length ∧
      r.seg.firstPen = i ∧ r.endVertex = i + carry + n ∧ r.seg.endedBy = none ∧
      segmentOfPens i none (ps.take n) = some r.seg ∧
      ps[0]? = some r.seg.a ∧
      ps[n - 1]? = some ((r.seg.c :: r.seg.more).getLast (by simp)) := by
  unfold openRow at ho
  obtain ⟨n, hn_mem, hmap⟩ := List.exists_of_findSome?_eq_some ho
  simp only [List.mem_reverse, sizes, List.mem_map, List.mem_range] at hn_mem
  obtain ⟨m, hm_lt, rfl⟩ := hn_mem
  obtain ⟨seg, hseg, rfl⟩ := Option.map_eq_some_iff.mp hmap
  set n := 3 + 2 * m
  have hn_le : n ≤ ps.length := by omega
  obtain ⟨_, hfp, hend⟩ := segmentOfPens_spec hseg
  obtain ⟨h0, hlast⟩ := seg_head_last_of_take hseg hn_le
  exact ⟨n, by omega, by omega, hn_le, hfp, rfl, hend, hseg, h0, hlast⟩

private theorem rawStartOverlap_of_seg_take {pens ps : List (Pen P)} {i n : Nat}
    {r : Option SegTermKind} {s : Segment P}
    (hps : ps = pens.drop i) (hseg : segmentOfPens i r (ps.take n) = some s) :
    RawStartOverlap pens i := by
  obtain ⟨htk, _, _⟩ := segmentOfPens_spec hseg
  rw [hps] at htk
  have h1 := (List.take_append_drop n (pens.drop i)).symm
  rw [htk] at h1
  exact ⟨s.a, s.b, s.c, s.more ++ (pens.drop i).drop n, by simpa [List.cons_append] using h1, s.common⟩

private theorem walk_m4a_rawValidAll (pens : List (Pen P)) (i carry : Nat)
    (ps : List (Pen P)) (fuel : Nat)
    (ch : pens.IsChain links)
    (hch_ps : ps.IsChain links)
    (hcarry_even : carry % 2 = 0)
    (hlen_rel : i + carry + ps.length = pens.length)
    (hhead : ∀ a, ps[0]? = some a → ∀ p0, pens[i]? = some p0 → a.start = p0.start)
    (htail : ps.tail = pens.drop (i + 1 + carry))
    (hov : ps = pens.drop i ∨ RawStartOverlap pens i) :
    RawValidAll pens (projRows (FM33.Absorb.walk i carry ps fuel)) := by
  induction fuel generalizing i carry ps with
  | zero =>
    intro r hr
    simp [FM33.Absorb.walk, projRows] at hr
  | succ f ih =>
    intro r hr
    unfold FM33.Absorb.walk at hr
    have hps_get_gt : ∀ j, 1 ≤ j → ps[j]? = pens[i + carry + j]? := by
      intro j hj
      cases ps with
      | nil =>
        have hlen0 : i + carry = pens.length := by simp at hlen_rel; omega
        simp [List.getElem?_eq_none (by omega : pens.length ≤ i + carry + j)]
      | cons p0 ps0 =>
        simp only [List.tail_cons] at htail
        have hj1 : j = (j - 1) + 1 := by omega
        rw [hj1, List.getElem?_cons_succ, htail, List.getElem?_drop]
        congr 1; omega
    cases hw : FM33.Absorb.winner i carry ps with
    | none =>
      rw [hw] at hr
      cases ho : openRow i carry ps with
      | none => simp [ho, projRows] at hr
      | some o =>
        simp [ho, projRows] at hr
        subst r
        obtain ⟨n, h3, hodd, hn_le, hfp, hev, _, hseg, h0, hlast⟩ := openRow_m4a_props ho
        have hraw_ov : RawStartOverlap pens i :=
          hov.elim (fun hps_eq => rawStartOverlap_of_seg_take hps_eq hseg) id
        rw [hfp, hev]
        apply segmentOfPens_raw_of_parts ch (by omega) (by omega) (by omega) hraw_ov
        intro p0 pLast hp0 hpLast
        have hst : o.seg.a.start = p0.start := hhead o.seg.a h0 p0 hp0
        have hdir : o.seg.a.dir = p0.dir := by simp only [Pen.dir, hst]
        have hlast_eq : pens[i + carry + n - 1]? = some ((o.seg.c :: o.seg.more).getLast (by simp)) := by
          rw [show i + carry + n - 1 = i + carry + (n - 1) by omega, ← hps_get_gt (n - 1) (by omega)]
          exact hlast
        rw [hlast_eq] at hpLast
        cases hpLast
        have hfwd := o.seg.forward
        rw [hdir, hst] at hfwd
        exact hfwd
    | some w =>
      rw [hw] at hr
      simp only [projRows, List.map_cons, List.mem_cons] at hr
      obtain ⟨h3, hodd, hn3, hfp, hev, hseg, a, f0, s0, t0, rest, k, hps_hd, h0, hlast,
        hdrop_ps, hf_dir, hov_next, hkle, hcut_st, hcut⟩ := winner_m4a_props hw
      have hdrop_orig : ps.drop w.size = pens.drop (i + carry + w.size) := by
        cases hps : ps with
        | nil => simp [hps] at hps_hd
        | cons p0 ps0 =>
          rw [hps] at htail
          simp only [List.tail_cons] at htail
          have h1 : (p0 :: ps0).drop w.size = ps0.drop (w.size - 1) := by
            have : w.size = (w.size - 1) + 1 := by omega
            conv_lhs => rw [this, List.drop_succ_cons]
          rw [h1, htail, List.drop_drop]
          congr 1; omega
      have hdrop_orig1 : ps.drop (w.size + 1) = pens.drop (i + carry + w.size + 1) := by
        have := congrArg List.tail hdrop_orig
        simpa [List.tail_drop] using this
      rcases hr with rfl | htail_mem
      · have hraw_ov : RawStartOverlap pens i :=
          hov.elim (fun hps_eq => rawStartOverlap_of_seg_take hps_eq hseg) id
        rw [hfp, hev]
        apply segmentOfPens_raw_of_parts ch (by omega) (by omega) (by omega) hraw_ov
        intro p0 pLast hp0 hpLast
        have hst : w.row.seg.a.start = p0.start := hhead w.row.seg.a h0 p0 hp0
        have hdir : w.row.seg.a.dir = p0.dir := by simp only [Pen.dir, hst]
        have hlast_eq : pens[i + carry + w.size - 1]? = some ((w.row.seg.c :: w.row.seg.more).getLast (by simp)) := by
          rw [show i + carry + w.size - 1 = i + carry + (w.size - 1) by omega, ← hps_get_gt (w.size - 1) (by omega)]
          exact hlast
        rw [hlast_eq] at hpLast
        cases hpLast
        have hfwd := w.row.seg.forward
        rw [hdir, hst] at hfwd
        exact hfwd
      · have hch_f : (f0 :: ps.drop (w.size + 1)).IsChain links := by
          have h1 : ps.drop w.size = f0 :: ps.drop (w.size + 1) := by
            have htl := congrArg List.tail hdrop_ps
            simp only [List.tail_drop, List.tail_cons] at htl
            rw [hdrop_ps, htl]
          rw [← h1]
          exact hch_ps.drop w.size
        have ⟨he_even, hch_next, he_le⟩ :
            w.cut.extra % 2 = 0 ∧ (w.cut.apply (ps.drop (w.size + 1))).IsChain links ∧
            w.cut.extra ≤ (ps.drop (w.size + 1)).length := by
          rcases hcut with ⟨_, hcle, hct⟩ | ⟨_, hceq⟩
          · obtain ⟨he2, hchn⟩ := cutAt_even_chain a.dir f0 (ps.drop (w.size + 1)) k w.cut hch_f hf_dir hct
            exact ⟨he2, hchn, by simp [List.length_drop]; omega⟩
          · rw [hceq]
            exact ⟨rfl, hch_f, Nat.zero_le _⟩
        have hraw_next : RawStartOverlap pens w.row.endVertex := by
          rw [hev]
          exact ⟨f0, s0, t0, rest, hdrop_orig.symm.trans hdrop_ps, hov_next⟩
        have hlen_next : w.row.endVertex + w.cut.extra + (w.cut.apply (ps.drop (w.size + 1))).length = pens.length := by
          simp only [hev, Cut.apply, List.length_cons, List.length_drop] at he_le ⊢
          omega
        have hhead_next : ∀ a', (w.cut.apply (ps.drop (w.size + 1)))[0]? = some a' →
            ∀ p0, pens[w.row.endVertex]? = some p0 → a'.start = p0.start := by
          intro a' ha' p0 hp0
          simp only [Cut.apply, List.getElem?_cons_zero, Option.some.injEq] at ha'
          subst a'
          have hget_f0 : pens[w.row.endVertex]? = some f0 := by
            rw [hev]
            have h1 : (pens.drop (i + carry + w.size))[0]? = some f0 := by
              rw [← hdrop_orig, hdrop_ps]; rfl
            simpa [List.getElem?_drop] using h1
          rw [hget_f0] at hp0
          cases hp0
          exact hcut_st
        have htail_next : (w.cut.apply (ps.drop (w.size + 1))).tail =
            pens.drop (w.row.endVertex + 1 + w.cut.extra) := by
          simp only [Cut.apply, List.tail_cons, hdrop_orig1, List.drop_drop, hev]
        exact ih w.row.endVertex w.cut.extra (w.cut.apply (ps.drop (w.size + 1)))
          hch_next he_even hlen_next hhead_next htail_next (Or.inr hraw_next) r htail_mem

/-- C 项成因定理（仅首笔并入 / 候选 3 M4a）：在任意共端链与合法起点下，
只做首笔并入（不做确认笔并入 `sweep`）输出的每一段（含未完成末段）全部通过主干 `segmentOfPens`。
故首笔并入永远不能单独造成原始切片不过 `segmentOfPens`。 -/
theorem absorb_m4a_rawValidAll (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hstart : start ≤ pens.length) :
    RawValidAll pens (FM33.Table2474.runC3 pens start) := by
  unfold FM33.Table2474.runC3 FM33.Absorb.trace
  exact walk_m4a_rawValidAll pens start 0 (pens.drop start) (pens.drop start).length
    ch (ch.drop start) rfl
    (by simp [List.length_drop]; omega)
    (fun a ha p0 hp0 => by
      simp only [List.getElem?_drop, Nat.add_zero] at ha
      rw [ha] at hp0; cases hp0; rfl)
    (by simp [List.tail_drop])
    (Or.inl rfl)

theorem absorb_m4a_rawValid (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hstart : start ≤ pens.length) :
    RawValid pens (FM33.Table2474.runC3 pens start) :=
  rawValid_of_rawValidAll (absorb_m4a_rawValidAll pens start ch hstart)

/-! ## 五、组合候选去 `sweep`（仅保留首笔并入 `cutAt` 与第 81 课观察器）同样恒满足 `RawValidAll` -/

/-- 组合候选去掉确认笔并入 `sweep` 后的轨迹步进：与 `FM33.Combo.walkB81` 仅差不做 `edit`/`sweep`。 -/
def walk81NoSweep (i carry : Nat) (ps : List (Pen P)) : Nat → List (Row P)
  | 0 => []
  | fuel + 1 =>
    match FM33.Combo.winner81 i carry ps with
    | none => (openRow i carry ps).toList
    | some w =>
      w.row :: walk81NoSweep w.row.endVertex w.cut.extra (w.cut.apply (ps.drop (w.size + 1))) fuel

/-- 组合候选去 `sweep` 对照版轨迹。 -/
def trace81NoSweep (pens : List (Pen P)) (start : Nat) : List (Row P) :=
  let ps := pens.drop start
  walk81NoSweep start 0 ps ps.length

private theorem atTime81_noSweep_props {ps : List (Pen P)} {i carry : Nat} {w : Win P}
    (hat : FM33.Combo.atTime81 i carry ps = some w) :
    3 ≤ w.size ∧ w.size % 2 = 1 ∧ w.size + 3 ≤ ps.length ∧
    w.row.seg.firstPen = i ∧ w.row.endVertex = i + carry + w.size ∧
    segmentOfPens i w.row.seg.endedBy (ps.take w.size) = some w.row.seg ∧
    ∃ (a f s t : Pen P) (rest : List (Pen P)) (k : Nat),
      ps.head? = some a ∧
      ps[0]? = some w.row.seg.a ∧
      ps[w.size - 1]? = some ((w.row.seg.c :: w.row.seg.more).getLast (by simp)) ∧
      ps.drop w.size = f :: s :: t :: rest ∧
      f.dir ≠ a.dir ∧
      overlapsList f.range [s.range, t.range] ∧
      k = ps.length - w.size - 1 ∧
      w.cut.head.start = f.start ∧
      ((w.row.seg.endedBy = some .noGap ∧ w.cut.extra ≤ k ∧
          cutAt a.dir f (ps.drop (w.size + 1)) k = some w.cut) ∨
       (w.row.seg.endedBy ≠ some .noGap ∧ w.cut = ⟨f, 0⟩)) := by
  unfold FM33.Combo.atTime81 at hat
  simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure] at hat
  obtain ⟨a, hhead, hfind⟩ := hat
  obtain ⟨n, hn_mem, hcand⟩ := List.exists_of_findSome?_eq_some hfind
  simp only [sizes, List.mem_map, List.mem_range] at hn_mem
  obtain ⟨m, hm_lt, rfl⟩ := hn_mem
  set n := 3 + 2 * m
  simp only [Option.bind_eq_some_iff] at hcand
  obtain ⟨r, hbrk, seg, hseg, f, haf, hcut_all⟩ := hcand
  set k := (ps.drop n).length - 1
  obtain ⟨_, hfp, hend⟩ := segmentOfPens_spec hseg
  have hbrk_copy := hbrk
  unfold FM33.Combo.breakPure81 at hbrk_copy
  cases hlast : (stdFeatureSeq a.dir (featureSeq a.dir (ps.take n))).getLast? with
  | none => simp [hlast] at hbrk_copy
  | some l =>
    rw [hlast] at hbrk_copy
    cases hdrop : ps.drop n with
    | nil => simp [hdrop] at hbrk_copy
    | cons f' r1 =>
      rw [hdrop] at haf; cases haf
      cases r1 with
      | nil => simp [hdrop] at hbrk_copy
      | cons s0 r2 =>
        cases r2 with
        | nil => simp [hdrop] at hbrk_copy
        | cons t0 rest =>
          rw [hdrop] at hbrk_copy
          dsimp only at hbrk_copy
          by_cases hg1 : (f.dir = a.dir || s0.dir ≠ a.dir || t0.dir = a.dir ||
              !decide (overlapsList f.range [s0.range, t0.range])) = true
          · rw [ite_eq_left hg1] at hbrk_copy; contradiction
          have hf_dir : f.dir ≠ a.dir := by intro heq; apply hg1; simp [heq]
          have hov : overlapsList f.range [s0.range, t0.range] := by
            by_contra hno
            apply hg1
            simp only [decide_eq_false hno, Bool.not_false, Bool.or_true]
          have hlen_drop : (ps.drop n).length = rest.length + 3 := by rw [hdrop]; simp
          have hn3 : n + 3 ≤ ps.length := by simp [List.length_drop] at hlen_drop; omega
          obtain ⟨h0, hlast_seg⟩ := seg_head_last_of_take hseg (by omega)
          have htail_eq : (ps.drop n).tail = ps.drop (n + 1) := List.tail_drop
          have hk_eq : k = ps.length - n - 1 := by simp [k, List.length_drop]
          by_cases hr_ng : r = .noGap
          · subst hr_ng
            rw [ite_eq_left rfl] at hcut_all
            simp only [Option.bind_eq_some_iff] at hcut_all
            obtain ⟨c, hc, hw⟩ := hcut_all
            cases hw
            rw [htail_eq] at hc
            obtain ⟨hcle, _, hst, _⟩ := cutAt_bounds a.dir f (ps.drop (n + 1)) k c hc
            refine ⟨by dsimp; omega, by dsimp; omega, hn3, hfp, by simp, by rw [hend]; exact hseg,
              a, f, s0, t0, rest, k, hhead, h0, hlast_seg, hdrop, hf_dir, hov, hk_eq, hst,
              Or.inl ⟨hend, hcle, hc⟩⟩
          · rw [ite_eq_right hr_ng] at hcut_all
            simp only [Option.bind_eq_some_iff] at hcut_all
            obtain ⟨c, hc, hw⟩ := hcut_all
            cases hc; cases hw
            refine ⟨by dsimp; omega, by dsimp; omega, hn3, hfp, by simp, by rw [hend]; exact hseg,
              a, f, s0, t0, rest, k, hhead, h0, hlast_seg, hdrop, hf_dir, hov, hk_eq, rfl,
              Or.inr ⟨by intro h; exact hr_ng (Option.some.inj (hend.symm.trans h)), rfl⟩⟩

private theorem winner81_noSweep_props {ps : List (Pen P)} {i carry : Nat} {w : Win P}
    (hw : FM33.Combo.winner81 i carry ps = some w) :
    3 ≤ w.size ∧ w.size % 2 = 1 ∧ w.size + 3 ≤ ps.length ∧
    w.row.seg.firstPen = i ∧ w.row.endVertex = i + carry + w.size ∧
    segmentOfPens i w.row.seg.endedBy (ps.take w.size) = some w.row.seg ∧
    ∃ (a f s t : Pen P) (rest : List (Pen P)) (k : Nat),
      ps.head? = some a ∧
      ps[0]? = some w.row.seg.a ∧
      ps[w.size - 1]? = some ((w.row.seg.c :: w.row.seg.more).getLast (by simp)) ∧
      ps.drop w.size = f :: s :: t :: rest ∧
      f.dir ≠ a.dir ∧
      overlapsList f.range [s.range, t.range] ∧
      k ≤ ps.length - w.size - 1 ∧
      w.cut.head.start = f.start ∧
      ((w.row.seg.endedBy = some .noGap ∧ w.cut.extra ≤ k ∧
          cutAt a.dir f (ps.drop (w.size + 1)) k = some w.cut) ∨
       (w.row.seg.endedBy ≠ some .noGap ∧ w.cut = ⟨f, 0⟩)) := by
  obtain ⟨t, ht_le, hat, _⟩ := (FM33.Stable.inits_clock ps (FM33.Combo.atTime81 i carry) w).mp hw
  obtain ⟨h3, hodd, hn3, hfp, hev, hseg, a, f, s0, t0, rest, k, hhead, h0, hlast_seg, hdrop_t,
    hf_dir, hov, hkeq, hst, hcut⟩ := atTime81_noSweep_props hat
  have ht_len : (ps.take t).length = t := List.length_take_of_le ht_le
  have hwt_le : w.size ≤ t := by omega
  have htk_eq : (ps.take t).take w.size = ps.take w.size := by
    rw [List.take_take, Nat.min_eq_left hwt_le]
  rw [htk_eq] at hseg
  have hps0 : ps[0]? = some w.row.seg.a := by
    rwa [List.getElem?_take_of_lt (by omega)] at h0
  have hps_head : ps.head? = some a := by
    have : (ps.take t)[0]? = some a := by simpa [List.head?_eq_getElem?] using hhead
    rw [List.getElem?_take_of_lt (by omega)] at this
    simpa [List.head?_eq_getElem?] using this
  have hps_last : ps[w.size - 1]? = some ((w.row.seg.c :: w.row.seg.more).getLast (by simp)) := by
    rwa [List.getElem?_take_of_lt (by omega)] at hlast_seg
  have hdrop_ps : ∃ rest', ps.drop w.size = f :: s0 :: t0 :: rest' := by
    have hpre : (ps.take t).drop w.size <+: ps.drop w.size := (List.take_prefix t ps).drop w.size
    rw [hdrop_t] at hpre
    obtain ⟨z, hz⟩ := hpre
    exact ⟨rest ++ z, by simpa [List.cons_append] using hz.symm⟩
  obtain ⟨rest', hdrop_ps'⟩ := hdrop_ps
  have htail_take : (ps.take t).drop (w.size + 1) = (ps.drop (w.size + 1)).take k := by
    rw [List.drop_take]; congr 1; omega
  refine ⟨h3, hodd, by omega, hfp, hev, hseg, a, f, s0, t0, rest', k, hps_head, hps0, hps_last,
    hdrop_ps', hf_dir, hov, by omega, hst, ?_⟩
  rcases hcut with ⟨hng, hcle, hct⟩ | hother
  · left
    refine ⟨hng, hcle, ?_⟩
    exact FM33.Absorb.B.cutAt_take_eq a.dir f (ps.drop (w.size + 1)) k w.cut (htail_take ▸ hct)
  · right; exact hother

private theorem walk81NoSweep_rawValidAll (pens : List (Pen P)) (i carry : Nat)
    (ps : List (Pen P)) (fuel : Nat)
    (ch : pens.IsChain links)
    (hch_ps : ps.IsChain links)
    (hcarry_even : carry % 2 = 0)
    (hlen_rel : i + carry + ps.length = pens.length)
    (hhead : ∀ a, ps[0]? = some a → ∀ p0, pens[i]? = some p0 → a.start = p0.start)
    (htail : ps.tail = pens.drop (i + 1 + carry))
    (hov : ps = pens.drop i ∨ RawStartOverlap pens i) :
    RawValidAll pens (projRows (walk81NoSweep i carry ps fuel)) := by
  induction fuel generalizing i carry ps with
  | zero =>
    intro r hr
    simp [walk81NoSweep, projRows] at hr
  | succ f ih =>
    intro r hr
    unfold walk81NoSweep at hr
    have hps_get_gt : ∀ j, 1 ≤ j → ps[j]? = pens[i + carry + j]? := by
      intro j hj
      cases ps with
      | nil =>
        have hlen0 : i + carry = pens.length := by simp at hlen_rel; omega
        simp [List.getElem?_eq_none (by omega : pens.length ≤ i + carry + j)]
      | cons p0 ps0 =>
        simp only [List.tail_cons] at htail
        have hj1 : j = (j - 1) + 1 := by omega
        rw [hj1, List.getElem?_cons_succ, htail, List.getElem?_drop]
        congr 1; omega
    cases hw : FM33.Combo.winner81 i carry ps with
    | none =>
      rw [hw] at hr
      cases ho : openRow i carry ps with
      | none => simp [ho, projRows] at hr
      | some o =>
        simp [ho, projRows] at hr
        subst r
        obtain ⟨n, h3, hodd, hn_le, hfp, hev, _, hseg, h0, hlast⟩ := openRow_m4a_props ho
        have hraw_ov : RawStartOverlap pens i :=
          hov.elim (fun hps_eq => rawStartOverlap_of_seg_take hps_eq hseg) id
        rw [hfp, hev]
        apply segmentOfPens_raw_of_parts ch (by omega) (by omega) (by omega) hraw_ov
        intro p0 pLast hp0 hpLast
        have hst : o.seg.a.start = p0.start := hhead o.seg.a h0 p0 hp0
        have hdir : o.seg.a.dir = p0.dir := by simp only [Pen.dir, hst]
        have hlast_eq : pens[i + carry + n - 1]? = some ((o.seg.c :: o.seg.more).getLast (by simp)) := by
          rw [show i + carry + n - 1 = i + carry + (n - 1) by omega, ← hps_get_gt (n - 1) (by omega)]
          exact hlast
        rw [hlast_eq] at hpLast
        cases hpLast
        have hfwd := o.seg.forward
        rw [hdir, hst] at hfwd
        exact hfwd
    | some w =>
      rw [hw] at hr
      simp only [projRows, List.map_cons, List.mem_cons] at hr
      obtain ⟨h3, hodd, hn3, hfp, hev, hseg, a, f0, s0, t0, rest, k, hps_hd, h0, hlast,
        hdrop_ps, hf_dir, hov_next, hkle, hcut_st, hcut⟩ := winner81_noSweep_props hw
      have hdrop_orig : ps.drop w.size = pens.drop (i + carry + w.size) := by
        cases hps : ps with
        | nil => simp [hps] at hps_hd
        | cons p0 ps0 =>
          rw [hps] at htail
          simp only [List.tail_cons] at htail
          have h1 : (p0 :: ps0).drop w.size = ps0.drop (w.size - 1) := by
            have : w.size = (w.size - 1) + 1 := by omega
            conv_lhs => rw [this, List.drop_succ_cons]
          rw [h1, htail, List.drop_drop]
          congr 1; omega
      have hdrop_orig1 : ps.drop (w.size + 1) = pens.drop (i + carry + w.size + 1) := by
        have := congrArg List.tail hdrop_orig
        simpa [List.tail_drop] using this
      rcases hr with rfl | htail_mem
      · have hraw_ov : RawStartOverlap pens i :=
          hov.elim (fun hps_eq => rawStartOverlap_of_seg_take hps_eq hseg) id
        rw [hfp, hev]
        apply segmentOfPens_raw_of_parts ch (by omega) (by omega) (by omega) hraw_ov
        intro p0 pLast hp0 hpLast
        have hst : w.row.seg.a.start = p0.start := hhead w.row.seg.a h0 p0 hp0
        have hdir : w.row.seg.a.dir = p0.dir := by simp only [Pen.dir, hst]
        have hlast_eq : pens[i + carry + w.size - 1]? = some ((w.row.seg.c :: w.row.seg.more).getLast (by simp)) := by
          rw [show i + carry + w.size - 1 = i + carry + (w.size - 1) by omega, ← hps_get_gt (w.size - 1) (by omega)]
          exact hlast
        rw [hlast_eq] at hpLast
        cases hpLast
        have hfwd := w.row.seg.forward
        rw [hdir, hst] at hfwd
        exact hfwd
      · have hch_f : (f0 :: ps.drop (w.size + 1)).IsChain links := by
          have h1 : ps.drop w.size = f0 :: ps.drop (w.size + 1) := by
            have htl := congrArg List.tail hdrop_ps
            simp only [List.tail_drop, List.tail_cons] at htl
            rw [hdrop_ps, htl]
          rw [← h1]
          exact hch_ps.drop w.size
        have ⟨he_even, hch_next, he_le⟩ :
            w.cut.extra % 2 = 0 ∧ (w.cut.apply (ps.drop (w.size + 1))).IsChain links ∧
            w.cut.extra ≤ (ps.drop (w.size + 1)).length := by
          rcases hcut with ⟨_, hcle, hct⟩ | ⟨_, hceq⟩
          · obtain ⟨he2, hchn⟩ := cutAt_even_chain a.dir f0 (ps.drop (w.size + 1)) k w.cut hch_f hf_dir hct
            exact ⟨he2, hchn, by simp [List.length_drop]; omega⟩
          · rw [hceq]
            exact ⟨rfl, hch_f, Nat.zero_le _⟩
        have hraw_next : RawStartOverlap pens w.row.endVertex := by
          rw [hev]
          exact ⟨f0, s0, t0, rest, hdrop_orig.symm.trans hdrop_ps, hov_next⟩
        have hlen_next : w.row.endVertex + w.cut.extra + (w.cut.apply (ps.drop (w.size + 1))).length = pens.length := by
          simp only [hev, Cut.apply, List.length_cons, List.length_drop] at he_le ⊢
          omega
        have hhead_next : ∀ a', (w.cut.apply (ps.drop (w.size + 1)))[0]? = some a' →
            ∀ p0, pens[w.row.endVertex]? = some p0 → a'.start = p0.start := by
          intro a' ha' p0 hp0
          simp only [Cut.apply, List.getElem?_cons_zero, Option.some.injEq] at ha'
          subst a'
          have hget_f0 : pens[w.row.endVertex]? = some f0 := by
            rw [hev]
            have h1 : (pens.drop (i + carry + w.size))[0]? = some f0 := by
              rw [← hdrop_orig, hdrop_ps]; rfl
            simpa [List.getElem?_drop] using h1
          rw [hget_f0] at hp0
          cases hp0
          exact hcut_st
        have htail_next : (w.cut.apply (ps.drop (w.size + 1))).tail =
            pens.drop (w.row.endVertex + 1 + w.cut.extra) := by
          simp only [Cut.apply, List.tail_cons, hdrop_orig1, List.drop_drop, hev]
        exact ih w.row.endVertex w.cut.extra (w.cut.apply (ps.drop (w.size + 1)))
          hch_next he_even hlen_next hhead_next htail_next (Or.inr hraw_next) r htail_mem

/-- C 项成因定理（组合候选去 `sweep`）：组合候选保留首笔并入 `cutAt` 与第 81 课观察器、
仅去掉确认笔并入 `sweep` 时，在任意共端链与合法起点下全部输出段（含未完成末段）仍恒通过 `segmentOfPens`。 -/
theorem comboNoSweep_rawValidAll (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hstart : start ≤ pens.length) :
    RawValidAll pens (projRows (trace81NoSweep pens start)) := by
  unfold trace81NoSweep
  exact walk81NoSweep_rawValidAll pens start 0 (pens.drop start) (pens.drop start).length
    ch (ch.drop start) rfl
    (by simp [List.length_drop]; omega)
    (fun a ha p0 hp0 => by
      simp only [List.getElem?_drop, Nat.add_zero] at ha
      rw [ha] at hp0; cases hp0; rfl)
    (by simp [List.tail_drop])
    (Or.inl rfl)

theorem comboNoSweep_rawValid (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hstart : start ≤ pens.length) :
    RawValid pens (projRows (trace81NoSweep pens start)) :=
  rawValid_of_rawValidAll (comboNoSweep_rawValidAll pens start ch hstart)

end FM33.Step4
