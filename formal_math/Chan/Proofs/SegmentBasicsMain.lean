module

public import Chan.Proofs.SegmentBasics

@[expose] public section

namespace Chan.Proofs.SegmentBasics

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path
open Chan.Proofs.PenBridge Chan.Proofs.PenBasics Chan.Proofs.SegLand

universe u

variable {P : Type u} [LinearOrder P]

private theorem pen_range_pos_of_ne (p : Pen P)
    (h : p.start.pivot.extreme ≠ p.stop.pivot.extreme) : p.range.lo < p.range.hi := by
  simp only [Pen.range]
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]; exact hlt
  · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]; exact hgt

private theorem landIdx_not_adv_of_getElem (d : Dir) (tip base L : P) (i k : Nat)
    (xs : List (Pen P)) (h : landIdx d tip base L i xs = some k) :
    ∀ (n : Nat) (p : Pen P), xs[n]? = some p → i + n ≤ k →
      advances d tip p.stop.pivot.extreme = false := by
  induction xs generalizing L i with
  | nil =>
    intro n p hn _
    simp at hn
  | cons q qs ih =>
    intro n p hn hle
    simp only [landIdx] at h
    by_cases hadv : advances d tip q.stop.pivot.extreme = true
    · rw [ite_eq_left hadv] at h; contradiction
    have hq : advances d tip q.stop.pivot.extreme = false := Bool.eq_false_iff.mpr hadv
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
      subst hn
      exact hq
    | succ m =>
      simp only [List.getElem?_cons_succ] at hn
      rw [ite_eq_right hadv] at h
      split at h
      · split at h
        · cases h; omega
        · exact ih (liftL d L q.stop.pivot.extreme) (i + 1) h m p hn (by omega)
      · exact ih L (i + 1) h m p hn (by omega)

private theorem modelCutAt_apply_pos (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat)
    (c : WorkCut P)
    (ch : (f :: xs).IsChain penLinks)
    (hg : ∀ d', penGeometry d' (f :: xs))
    (hpos : ∀ p ∈ f :: xs, p.range.lo < p.range.hi)
    (hr : f.dir ≠ d)
    (hit : landIdx d f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 xs = some k)
    (hc : modelCutAt d f xs k = some c) :
    ∀ p ∈ c.apply xs, p.range.lo < p.range.hi := by
  obtain ⟨pre, b', mid', s, t, tail, heq, hk, hm, hle, hdir, _, _, _, _, _, _, _⟩ :=
    locate_land_all d f xs k ch hr hit
  obtain ⟨c', hc', hex, hst, hstop⟩ :=
    modelCutAt_located d f b' xs pre (mid' ++ s :: t :: tail) k heq hm hle hdir
  rw [hc] at hc'; cases hc'
  have heven : c.extra % 2 = 0 := (modelCutAt_even_chain d f xs k c ch hr hc).1
  intro p hp
  simp only [WorkCut.apply, List.mem_cons] at hp
  rcases hp with rfl | hmem
  · cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      have hbf : f = b' := heq.1
      have hpos_f := hpos f (by simp)
      have hne_f : f.start.pivot.extreme ≠ f.stop.pivot.extreme := by
        intro heq_e
        simp only [Pen.range, heq_e, min_self, max_self, lt_self_iff_false] at hpos_f
      apply pen_range_pos_of_ne
      rw [hst, hstop, ← hbf]
      exact hne_f
    | cons a pre' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, hxs_eq⟩ := heq
      have hpre'_ne : pre' ≠ [] := by
        intro hnil
        subst hnil
        simp only [List.length_singleton] at hex
        omega
      let u := pre'.getLast hpre'_ne
      have hpre'_pos : 0 < pre'.length := List.length_pos_of_ne_nil hpre'_ne
      have hu_get : xs[pre'.length - 1]? = some u := by
        rw [hxs_eq, List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
        congr 1
        exact (List.getLast_eq_getElem hpre'_ne).symm
      have hb'_get : xs[pre'.length]? = some b' := by
        rw [hxs_eq, List.getElem?_append_right (Nat.le_refl _)]
        simp
      have hu_not_adv : advances d f.start.pivot.extreme u.stop.pivot.extreme = false :=
        landIdx_not_adv_of_getElem d f.start.pivot.extreme f.stop.pivot.extreme
          f.stop.pivot.extreme 1 k xs hit (pre'.length - 1) u hu_get (by simp at hk; omega)
      have ch_xs : xs.IsChain penLinks := ch.tail
      have hlt_xs : pre'.length - 1 + 1 < xs.length := by
        rw [hxs_eq]; simp; omega
      have hlink_raw := List.isChain_iff_getElem.mp ch_xs (pre'.length - 1) hlt_xs
      have hu_eq : xs[pre'.length - 1] = u := by
        have h1 := List.getElem?_eq_getElem (show pre'.length - 1 < xs.length by omega)
        rw [hu_get] at h1; exact Option.some.inj h1.symm
      have hb'_eq : xs[pre'.length - 1 + 1] = b' := by
        have hidx : pre'.length - 1 + 1 = pre'.length := by omega
        have h1 := List.getElem?_eq_getElem (show pre'.length - 1 + 1 < xs.length by omega)
        have hb'_get' : xs[pre'.length - 1 + 1]? = some b' := by simpa [hidx] using hb'_get
        rw [hb'_get'] at h1; exact Option.some.inj h1.symm
      have hub_link : penLinks u b' := by
        rw [← hu_eq, ← hb'_eq]; exact hlink_raw
      have hub_e : u.stop.pivot.extreme = b'.start.pivot.extreme :=
        congrArg LocalFractal.extreme hub_link
      have hb'_mem : b' ∈ f :: xs := by
        rw [hxs_eq]; simp
      have hb'_pos : b'.range.lo < b'.range.hi := hpos b' hb'_mem
      have hb'_fit : penFits d b' := hg d b' hb'_mem (by rw [hdir]; exact hr)
      apply pen_range_pos_of_ne
      rw [hst, hstop]
      cases hd : d with
      | up =>
        simp only [hd, penFits, penNear, penFar, ite_true] at hb'_fit
        simp only [hd, advances, ite_true, decide_eq_false_iff_not, not_lt] at hu_not_adv
        rw [hb'_fit.1, hb'_fit.2] at hb'_pos
        exact ne_of_gt (lt_of_lt_of_le hb'_pos (hub_e ▸ hu_not_adv))
      | down =>
        simp only [hd, penFits, penNear, penFar, reduceCtorEq, ite_false] at hb'_fit
        simp only [hd, advances, reduceCtorEq, ite_false, decide_eq_false_iff_not, not_lt] at hu_not_adv
        rw [hb'_fit.1, hb'_fit.2] at hb'_pos
        exact ne_of_lt (lt_of_le_of_lt (hub_e ▸ hu_not_adv) hb'_pos)
  · exact hpos p (List.mem_cons_of_mem f (List.mem_of_mem_drop hmem))

private theorem editConfirmOnce_pos (j : Nat) (ps : List (Pen P))
    (ch : ps.IsChain penLinks) (hg : ∀ d', penGeometry d' ps)
    (hpos : ∀ p ∈ ps, p.range.lo < p.range.hi) :
    ∀ p ∈ (editConfirmOnce j ps).1, p.range.lo < p.range.hi := by
  induction j generalizing ps with
  | zero =>
    cases ps with
    | nil => exact hpos
    | cons a xs =>
      rw [editConfirmOnce_zero_cons]
      rcases modelSweep1_cases a xs with h0 | ⟨x, b, bs, g, rfl, inc, hsp, h2⟩
      · simpa [h0, WorkCut.apply] using hpos
      · rw [h2]
        intro p hp
        simp only [WorkCut.apply, List.mem_cons] at hp
        rcases hp with rfl | hmem
        · obtain ⟨hst, hstop⟩ := splice_ends hsp
          have hax := (List.isChain_cons_cons.mp ch).1
          have hxb := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp ch).2).1
          have hax_ne : a.dir ≠ x.dir := dir_next hax
          have hxb_ne : x.dir ≠ b.dir := dir_next hxb
          have hab_dir : a.dir = b.dir := by
            cases ha : a.dir <;> cases hx : x.dir <;> cases hb : b.dir <;> simp_all
          have hb_pos : b.range.lo < b.range.hi := hpos b (by simp)
          apply pen_range_pos_of_ne
          rw [hst, hstop]
          cases ha : a.dir with
          | up =>
            have hb_up : b.dir = .up := hab_dir.symm.trans ha
            have hfa := hg .down a (by simp) (by simp [ha])
            have hfb := hg .down b (by simp) (by simp [hb_up])
            simp only [penFits, penNear, penFar, reduceCtorEq, ite_false] at hfa hfb
            have hlo : a.range.lo ≤ b.range.lo := inc.1
            rw [hfa.1, hfb.1] at hlo
            rw [hfb.1, hfb.2] at hb_pos
            exact ne_of_lt (lt_of_le_of_lt hlo hb_pos)
          | down =>
            have hb_dn : b.dir = .down := hab_dir.symm.trans ha
            have hfa := hg .up a (by simp) (by simp [ha])
            have hfb := hg .up b (by simp) (by simp [hb_dn])
            simp only [penFits, penNear, penFar, ite_true] at hfa hfb
            have hhi : b.range.hi ≤ a.range.hi := inc.2
            rw [hfa.1, hfb.1] at hhi
            rw [hfb.1, hfb.2] at hb_pos
            exact ne_of_gt (lt_of_lt_of_le hb_pos hhi)
        · exact hpos p (by simp [List.mem_of_mem_drop hmem])
  | succ j ih =>
    cases ps with
    | nil => exact hpos
    | cons a xs =>
      simp only [editConfirmOnce]
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact hpos p (by simp)
      · exact ih xs ch.tail (fun d' q hq => hg d' q (by simp [hq]))
          (fun q hq => hpos q (by simp [hq])) p hmem

private theorem segmentOfPens_triple_isSome (p0 p1 p2 : Pen P)
    (ch : [p0, p1, p2].IsChain penLinks)
    (hg : ∀ d', penGeometry d' [p0, p1, p2])
    (hpos2 : p2.range.lo < p2.range.hi)
    (hnot : advances p0.dir.flip p0.start.pivot.extreme p1.stop.pivot.extreme = false) :
    (segmentOfPens 0 none [p0, p1, p2]).isSome = true := by
  have h01 := (List.isChain_cons_cons.mp ch).1
  have h12 := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp ch).2).1
  have h01_ne : p0.dir ≠ p1.dir := dir_next h01
  have h12_ne : p1.dir ≠ p2.dir := dir_next h12
  have h02_dir : p2.dir = p0.dir := by
    cases h0 : p0.dir <;> cases h1 : p1.dir <;> cases h2 : p2.dir <;> simp_all
  have h01_e : p0.stop.pivot.extreme = p1.start.pivot.extreme := congrArg LocalFractal.extreme h01
  have h12_e : p1.stop.pivot.extreme = p2.start.pivot.extreme := congrArg LocalFractal.extreme h12
  have hch3 : [p0, p1, p2].IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) :=
    List.isChain_cons_cons.mpr ⟨⟨h01_ne, h01⟩,
      List.isChain_cons_cons.mpr ⟨⟨h12_ne, h12⟩, List.isChain_singleton p2⟩⟩
  have hgeom : overlapsList p0.range [p1.range, p2.range] ∧
      advances p0.dir p0.start.pivot.extreme p2.stop.pivot.extreme = true := by
    cases h0 : p0.dir with
    | up =>
      have h1 : p1.dir = .down := by cases h1' : p1.dir <;> simp_all
      have h2 : p2.dir = .up := h02_dir.trans h0
      have hf0 := hg .down p0 (by simp) (by simp [h0])
      have hf1 := hg .up p1 (by simp) (by simp [h1])
      have hf2 := hg .down p2 (by simp) (by simp [h2])
      simp only [penFits, penNear, penFar, reduceCtorEq, ite_false] at hf0 hf2
      simp only [penFits, penNear, penFar, ite_true] at hf1
      simp only [h0, Dir.flip, advances, reduceCtorEq, ite_false, decide_eq_false_iff_not, not_lt] at hnot
      have hlo0 : p0.range.lo ≤ p1.stop.pivot.extreme := hf0.1.symm ▸ hnot
      have hlo1 : p1.range.lo ≤ p1.stop.pivot.extreme := le_of_eq hf1.2
      have hlo2 : p2.range.lo ≤ p1.stop.pivot.extreme := le_of_eq (hf2.1.trans h12_e.symm)
      have hhi0 : p1.stop.pivot.extreme ≤ p0.range.hi := by
        rw [hf0.2, h01_e, ← hf1.1, ← hf1.2]; exact p1.range.ordered
      have hhi1 : p1.stop.pivot.extreme ≤ p1.range.hi := by
        rw [← hf1.2]; exact p1.range.ordered
      have hhi2 : p1.stop.pivot.extreme ≤ p2.range.hi := by
        rw [h12_e, ← hf2.1]; exact p2.range.ordered
      refine ⟨?_, ?_⟩
      · simp only [overlapsList, List.foldl_cons, List.foldl_nil]
        exact le_trans (max_le (max_le hlo0 hlo1) hlo2) (le_min (le_min hhi0 hhi1) hhi2)
      · simp only [advances, ite_true, decide_eq_true_eq]
        rw [hf2.1, hf2.2] at hpos2
        exact lt_of_le_of_lt (h12_e ▸ hnot) hpos2
    | down =>
      have h1 : p1.dir = .up := by cases h1' : p1.dir <;> simp_all
      have h2 : p2.dir = .down := h02_dir.trans h0
      have hf0 := hg .up p0 (by simp) (by simp [h0])
      have hf1 := hg .down p1 (by simp) (by simp [h1])
      have hf2 := hg .up p2 (by simp) (by simp [h2])
      simp only [penFits, penNear, penFar, ite_true] at hf0 hf2
      simp only [penFits, penNear, penFar, reduceCtorEq, ite_false] at hf1
      simp only [h0, Dir.flip, advances, ite_true, decide_eq_false_iff_not, not_lt] at hnot
      have hlo0 : p0.range.lo ≤ p1.stop.pivot.extreme := by
        rw [hf0.2, h01_e, ← hf1.1, ← hf1.2]; exact p1.range.ordered
      have hlo1 : p1.range.lo ≤ p1.stop.pivot.extreme := by
        rw [← hf1.2]; exact p1.range.ordered
      have hlo2 : p2.range.lo ≤ p1.stop.pivot.extreme := by
        rw [h12_e, ← hf2.1]; exact p2.range.ordered
      have hhi0 : p1.stop.pivot.extreme ≤ p0.range.hi := hf0.1.symm ▸ hnot
      have hhi1 : p1.stop.pivot.extreme ≤ p1.range.hi := le_of_eq hf1.2.symm
      have hhi2 : p1.stop.pivot.extreme ≤ p2.range.hi := le_of_eq (h12_e.trans hf2.1.symm)
      refine ⟨?_, ?_⟩
      · simp only [overlapsList, List.foldl_cons, List.foldl_nil]
        exact le_trans (max_le (max_le hlo0 hlo1) hlo2) (le_min (le_min hhi0 hhi1) hhi2)
      · simp only [advances, reduceCtorEq, ite_false, decide_eq_true_eq]
        rw [hf2.1, hf2.2] at hpos2
        exact lt_of_lt_of_le hpos2 (h12_e ▸ hnot)
  dsimp only [segmentOfPens]
  rw [dite_eq_left ⟨hgeom.1, rfl, hch3, hgeom.2⟩]
  rfl

private theorem openRow_isSome_of_triple (p0 p1 p2 : Pen P) (rest : List (Pen P))
    (hseg3 : (segmentOfPens 0 none [p0, p1, p2]).isSome = true) :
    (openRow 0 0 (p0 :: p1 :: p2 :: rest)).isSome = true := by
  cases ho : openRow 0 0 (p0 :: p1 :: p2 :: rest) with
  | some _ => rfl
  | none =>
    exfalso
    unfold openRow at ho
    have hmem3 : 3 ∈ (sizes (p0 :: p1 :: p2 :: rest).length).reverse := by
      rw [List.mem_reverse, sizes, List.mem_map]
      refine ⟨0, List.mem_range.mpr ?_, by omega⟩
      simp only [List.length_cons]
      omega
    have h3none := List.findSome?_eq_none_iff.mp ho 3 hmem3
    have htk3 : (p0 :: p1 :: p2 :: rest).take 3 = [p0, p1, p2] := rfl
    rw [htk3] at h3none
    cases hs3 : segmentOfPens 0 none [p0, p1, p2] with
    | none => simp [hs3] at hseg3
    | some _ => simp [hs3] at h3none

private theorem segmentBreak_main_not_adv_second {d : Dir} {before after : List (Pen P)}
    {r : SegTermKind} {f s0 t0 : Pen P} {rest : List (Pen P)}
    (hafter : after = f :: s0 :: t0 :: rest)
    (hbrk : segmentBreak .main d before after = some r) :
    advances d f.start.pivot.extreme s0.stop.pivot.extreme = false := by
  unfold segmentBreak at hbrk
  rw [hafter] at hbrk
  cases hlast : (stdFeatureSeq d (featureSeq d before)).getLast? with
  | none => simp [hlast] at hbrk
  | some l =>
    rw [hlast] at hbrk
    dsimp only at hbrk
    by_cases hg1 : (f.dir = d || s0.dir ≠ d || t0.dir = d ||
        !decide (overlapsList f.range [s0.range, t0.range])) = true
    · rw [ite_eq_left hg1] at hbrk; contradiction
    rw [ite_eq_right hg1] at hbrk
    by_cases hg2 : (!advances d (if d = .up then l.range.hi else l.range.lo) f.start.pivot.extreme) = true
    · rw [ite_eq_left hg2] at hbrk; contradiction
    rw [ite_eq_right hg2] at hbrk
    simp only [ite_true] at hbrk
    have hs0_dir : s0.dir = d := by
      by_contra hne
      have : (f.dir = d || s0.dir ≠ d || t0.dir = d ||
          !decide (overlapsList f.range [s0.range, t0.range])) = true := by
        simp [hne]
      exact hg1 this
    unfold observeBreakMain at hbrk
    dsimp only at hbrk
    by_contra hnot
    have hadv : advances d f.start.pivot.extreme s0.stop.pivot.extreme = true :=
      Bool.eq_true_of_not_eq_false hnot
    cases hmode : (if hasFeatureGap l ⟨f.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩
        then SegTermKind.secondFractal else SegTermKind.noGap) with
    | noGap =>
      rw [hmode] at hbrk
      simp [hadv] at hbrk
    | secondFractal =>
      rw [hmode] at hbrk
      simp [hs0_dir, hadv] at hbrk

private theorem openRow_endedBy_none_aux {ps : List (Pen P)} {r : WorkRow P}
    (ho : openRow 0 0 ps = some r) : r.seg.endedBy = none := by
  obtain ⟨n, _, hn⟩ := List.exists_of_findSome?_eq_some ho
  obtain ⟨s, hs, hr⟩ := Option.map_eq_some_iff.mp hn
  subst hr
  exact segmentOfPens_endedBy 0 none (ps.take n) s hs

private theorem modelWalk_last_unconfirmed :
    ∀ (fuel : Nat) (pos : Nat → Nat) (ps : List (Pen P)),
      ps.length ≤ fuel →
      ps.IsChain penLinks →
      (∀ d', penGeometry d' ps) →
      (∀ p ∈ ps, p.range.lo < p.range.hi) →
      ∀ r ∈ (modelWalk pos ps fuel).getLast?, r.seg.endedBy = none := by
  intro fuel
  induction fuel with
  | zero =>
    intro pos ps _ _ _ _ r hr
    simp [modelWalk] at hr
  | succ f ih =>
    intro pos ps hfuel ch hg hpos
    simp only [modelWalk]
    cases hw : modelWinner 0 0 ps with
    | none =>
      cases ho : openRow 0 0 ps with
      | none =>
        intro r hr; simp at hr
      | some r0 =>
        intro r hr
        simp only [Option.toList_some, List.map_cons, List.map_nil, List.getLast?_singleton,
          Option.mem_def, Option.some.injEq] at hr
        subst hr
        simpa [rowAt] using openRow_endedBy_none_aux ho
    | some w =>
      obtain ⟨h3, _, hn3, _, _, _, a, f0, s0, t0, rest, rk, k, t,
        ht_le, ht_eq, _, _, _, _, hend, hci, hdrop, hfdir, _, hbrk, hkle, hcase⟩ :=
        modelWinner_extract ps w ch hg hw
      have hdrop_n : ps.drop w.size = f0 :: ps.drop (w.size + 1) := by
        have htl := congrArg List.tail hdrop
        simp only [List.tail_drop, List.tail_cons] at htl
        rw [hdrop, htl]
      have hch_f : (f0 :: ps.drop (w.size + 1)).IsChain penLinks := hdrop_n ▸ ch.drop w.size
      have hhg_f : ∀ d', penGeometry d' (f0 :: ps.drop (w.size + 1)) := fun d' q hq =>
        hg d' q (List.mem_of_mem_drop (hdrop_n.symm ▸ hq))
      have hpos_f : ∀ q ∈ f0 :: ps.drop (w.size + 1), q.range.lo < q.range.hi := fun q hq =>
        hpos q (List.mem_of_mem_drop (hdrop_n.symm ▸ hq))
      set res := modelReduceB1 w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))
      set pos' := shift pos w.size w.cut.extra (k - w.cut.extra) res.2
      have hwalk_eq : modelWalk (shift pos w.size w.cut.extra (w.row.confirmIdx.getD 0 - w.cut.extra)
          (modelReduceB1 w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) (ps.drop (w.size + 1))).2)
          (modelReduceB1 w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) (ps.drop (w.size + 1))).1 f =
          modelWalk pos' res.1 f := by
        simp only [pos', res, hci, Option.getD_some]
      dsimp only
      rw [hwalk_eq]
      have ⟨hqs_ch, hqs_hg, hqs_pos, hqs_len, hqs_ge3, hqs_open⟩ :
          res.1.IsChain penLinks ∧
          (∀ d', penGeometry d' res.1) ∧
          (∀ q ∈ res.1, q.range.lo < q.range.hi) ∧
          res.1.length ≤ f ∧
          3 ≤ res.1.length ∧
          (openRow 0 0 res.1).isSome = true := by
        rcases hcase with ⟨rfl, hcek, hcut_ps, hland, mid', s', t', tail', happly, hk_eq, hmid_even,
            hskips, hs'_not, _, _, _, hch_app, hhg_app⟩ | ⟨hne, hceq⟩
        · have hres_eq : res = editConfirmOnce (k - w.cut.extra) (w.cut.apply (ps.drop (w.size + 1))) := by
            simp [res, hend, modelReduceB1]
          have hch_res : res.1.IsChain penLinks := by
            rw [hres_eq]; exact (editConfirmOnce_good .up _ _ hch_app (hhg_app .up)).1
          have hhg_res : ∀ d', penGeometry d' res.1 := fun d' => by
            rw [hres_eq]; exact (editConfirmOnce_good d' _ _ hch_app (hhg_app d')).2.1
          have hpos_app : ∀ q ∈ w.cut.apply (ps.drop (w.size + 1)), q.range.lo < q.range.hi :=
            modelCutAt_apply_pos a.dir f0 (ps.drop (w.size + 1)) k w.cut hch_f hhg_f hpos_f hfdir hland hcut_ps
          have hpos_res : ∀ q ∈ res.1, q.range.lo < q.range.hi := by
            rw [hres_eq]; exact editConfirmOnce_pos _ _ hch_app hhg_app hpos_app
          have hlen_res : res.1.length ≤ f := by
            have h1 := editConfirmOnce_len (k - w.cut.extra) (w.cut.apply (ps.drop (w.size + 1)))
            have hca : (w.cut.apply (ps.drop (w.size + 1))).length = ps.length - w.size - w.cut.extra := by
              simp only [WorkCut.apply, List.length_cons, List.length_drop]; omega
            rw [hres_eq]
            omega
          have hst_head : w.cut.head.start = f0.start :=
            (modelCutAt_bounds a.dir f0 (ps.drop (w.size + 1)) k w.cut hcut_ps).2.2.1
          have hhead_flip : w.cut.head.dir.flip = a.dir := by
            have hd : w.cut.head.dir = f0.dir := by simp only [Pen.dir, hst_head]
            rw [hd]
            cases hf0d : f0.dir <;> cases had : a.dir <;> simp_all [Dir.flip]
          have hpre_eq : w.cut.apply (ps.drop (w.size + 1)) =
              (w.cut.head :: (mid' ++ [s'])) ++ t' :: tail' := by
            rw [happly]; simp [List.append_assoc]
          have hpre_len : (w.cut.head :: (mid' ++ [s'])).length = k - w.cut.extra := by
            simp; omega
          have hres1_eq : res.1 =
              (w.cut.head :: (mid' ++ [s'])) ++ (modelSweep1 t' tail').apply tail' := by
            rw [hres_eq, hpre_eq, ← hpre_len, editConfirmOnce_append]
          have h3_and_open : 3 ≤ res.1.length ∧ (openRow 0 0 res.1).isSome = true := by
            cases mid' with
            | nil =>
              have hres_cons : res.1 = w.cut.head :: s' :: (modelSweep1 t' tail').head ::
                  tail'.drop (modelSweep1 t' tail').extra := by
                simpa [WorkCut.apply] using hres1_eq
              have hch3 : [w.cut.head, s', (modelSweep1 t' tail').head].IsChain penLinks := by
                rw [hres_cons] at hch_res
                exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hch_res).1,
                  List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch_res).2).1,
                    List.isChain_singleton _⟩⟩
              have hhg3 : ∀ d', penGeometry d' [w.cut.head, s', (modelSweep1 t' tail').head] := by
                intro d' q hq
                apply hhg_res d' q
                rw [hres_cons]
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with rfl | rfl | rfl <;> simp
              have hpos2 : (modelSweep1 t' tail').head.range.lo < (modelSweep1 t' tail').head.range.hi := by
                apply hpos_res
                rw [hres_cons]; simp
              have hnot_h : advances w.cut.head.dir.flip w.cut.head.start.pivot.extreme
                  s'.stop.pivot.extreme = false := by
                rw [hhead_flip, hst_head]; exact hs'_not
              have hseg3 := segmentOfPens_triple_isSome _ _ _ hch3 hhg3 hpos2 hnot_h
              refine ⟨by rw [hres_cons]; simp, ?_⟩
              rw [hres_cons]
              exact openRow_isSome_of_triple _ _ _ _ hseg3
            | cons u1 mid1 =>
              cases mid1 with
              | nil => simp at hmid_even
              | cons d1 midRest =>
                have hres_cons : res.1 = w.cut.head :: u1 :: d1 ::
                    (midRest ++ [s'] ++ (modelSweep1 t' tail').apply tail') := by
                  simpa [List.append_assoc] using hres1_eq
                have hch3 : [w.cut.head, u1, d1].IsChain penLinks := by
                  rw [hres_cons] at hch_res
                  exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hch_res).1,
                    List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch_res).2).1,
                      List.isChain_singleton _⟩⟩
                have hhg3 : ∀ d', penGeometry d' [w.cut.head, u1, d1] := by
                  intro d' q hq
                  apply hhg_res d' q
                  rw [hres_cons]
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                  rcases hq with rfl | rfl | rfl <;> simp
                have hpos2 : d1.range.lo < d1.range.hi := by
                  apply hpos_res
                  rw [hres_cons]; simp
                have hnot_h : advances w.cut.head.dir.flip w.cut.head.start.pivot.extreme
                    u1.stop.pivot.extreme = false := by
                  rw [hhead_flip, hst_head]
                  exact (hskips u1 (by simp)).1
                have hseg3 := segmentOfPens_triple_isSome _ _ _ hch3 hhg3 hpos2 hnot_h
                refine ⟨by rw [hres_cons]; simp, ?_⟩
                rw [hres_cons]
                exact openRow_isSome_of_triple _ _ _ _ hseg3
          exact ⟨hch_res, hhg_res, hpos_res, hlen_res, h3_and_open.1, h3_and_open.2⟩
        · have hne_some : some rk ≠ some .noGap := fun h => hne (Option.some.inj h)
          have hres1 : res.1 = f0 :: s0 :: t0 :: rest := by
            have h1 : res.1 = f0 :: ps.drop (w.size + 1) := by
              simp [res, hend, modelReduceB1, hne_some, hceq, WorkCut.apply]
            rw [h1, ← hdrop_n, hdrop]
          have hch_res : res.1.IsChain penLinks := by
            rw [hres1, ← hdrop]; exact ch.drop w.size
          have hhg_res : ∀ d', penGeometry d' res.1 := fun d' q hq => by
            rw [hres1, ← hdrop] at hq
            exact hg d' q (List.mem_of_mem_drop hq)
          have hpos_res : ∀ q ∈ res.1, q.range.lo < q.range.hi := fun q hq => by
            rw [hres1, ← hdrop] at hq
            exact hpos q (List.mem_of_mem_drop hq)
          have hlen_res : res.1.length ≤ f := by
            rw [hres1, ← hdrop, List.length_drop]; omega
          have hf0_flip : f0.dir.flip = a.dir := by
            cases hf0d : f0.dir <;> cases had : a.dir <;> simp_all [Dir.flip]
          have htail_take : (ps.take t).drop w.size = f0 :: s0 :: t0 :: (rest.take (k - 2)) := by
            rw [List.drop_take, show t - w.size = k + 1 by omega, hdrop]
            have hk2 : 2 ≤ k := by
              by_contra hlt
              have hle1 : k ≤ 1 := by omega
              have hlen_after : ((ps.take t).drop w.size).length = k + 1 := by
                simp [List.length_drop, List.length_take]; omega
              unfold segmentBreak at hbrk
              cases hlast : (stdFeatureSeq a.dir (featureSeq a.dir (ps.take w.size))).getLast? with
              | none => simp [hlast] at hbrk
              | some l =>
                rw [hlast] at hbrk
                cases ha : (ps.take t).drop w.size with
                | nil => simp [ha] at hbrk
                | cons p1 l1 =>
                  cases l1 with
                  | nil => simp [ha] at hbrk
                  | cons p2 l2 =>
                    cases l2 with
                    | nil => simp [ha] at hbrk
                    | cons p3 l3 =>
                      rw [ha] at hlen_after
                      simp at hlen_after
                      omega
            conv_lhs => rw [show k + 1 = (k - 2) + 3 by omega]
            simp [List.take_succ_cons]
          have hs0_not : advances a.dir f0.start.pivot.extreme s0.stop.pivot.extreme = false :=
            segmentBreak_main_not_adv_second htail_take hbrk
          have hch3 : [f0, s0, t0].IsChain penLinks := by
            rw [hres1] at hch_res
            exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hch_res).1,
              List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch_res).2).1,
                List.isChain_singleton _⟩⟩
          have hhg3 : ∀ d', penGeometry d' [f0, s0, t0] := by
            intro d' q hq
            apply hhg_res d' q
            rw [hres1]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl <;> simp
          have hpos2 : t0.range.lo < t0.range.hi := hpos_res t0 (by rw [hres1]; simp)
          have hseg3 := segmentOfPens_triple_isSome f0 s0 t0 hch3 hhg3 hpos2 (hf0_flip ▸ hs0_not)
          refine ⟨hch_res, hhg_res, hpos_res, hlen_res, by rw [hres1]; simp, ?_⟩
          rw [hres1]
          exact openRow_isSome_of_triple f0 s0 t0 rest hseg3
      have htl_ne : modelWalk pos' res.1 f ≠ [] := by
        cases hf' : f with
        | zero => omega
        | succ f' =>
          simp only [modelWalk]
          cases hw2 : modelWinner 0 0 res.1 with
          | some _ => simp
          | none =>
            cases ho2 : openRow 0 0 res.1 with
            | none => simp [ho2] at hqs_open
            | some _ => simp
      have hlast_eq : (rowAt pos w.row :: modelWalk pos' res.1 f).getLast? =
          (modelWalk pos' res.1 f).getLast? := by
        cases htl : modelWalk pos' res.1 f with
        | nil => exact absurd htl htl_ne
        | cons r2 rs2 => rfl
      intro r hr
      rw [hlast_eq] at hr
      exact ih pos' res.1 hqs_len hqs_ch hqs_hg hqs_pos r hr

private theorem filterMap_last_endedBy_none (pens : List (Pen P)) (rs : List (WorkRow P))
    (hall : ∀ r ∈ rs, RawSegValid pens (r.seg.firstPen, r.endVertex, r.seg.endedBy))
    (hlast : ∀ r ∈ rs.getLast?, r.seg.endedBy = none) :
    ∀ s ∈ (rs.filterMap (rawSegmentOfRow pens)).getLast?, s.endedBy = none := by
  induction rs with
  | nil =>
    intro s hs; simp at hs
  | cons r rs ih =>
    obtain ⟨s0, hs0, _, _, hend0, _, _, _⟩ := rawSegmentOfRow_of_valid pens r (hall r (by simp))
    cases rs with
    | nil =>
      intro s hs
      simp only [List.filterMap_cons, List.filterMap_nil, hs0, List.getLast?_singleton,
        Option.mem_def, Option.some.injEq] at hs
      subst hs
      rw [hend0]
      exact hlast r (by simp)
    | cons r1 rs1 =>
      have hall_tl : ∀ x ∈ r1 :: rs1, RawSegValid pens (x.seg.firstPen, x.endVertex, x.seg.endedBy) :=
        fun x hx => hall x (List.mem_cons_of_mem r hx)
      obtain ⟨s1, hs1, _, _, _, _, _, _⟩ := rawSegmentOfRow_of_valid pens r1 (hall_tl r1 (by simp))
      have hlast_tl : ∀ x ∈ (r1 :: rs1).getLast?, x.seg.endedBy = none := by
        intro x hx
        exact hlast x (by simpa [List.getLast?_cons_cons] using hx)
      intro s hs
      simp only [List.filterMap_cons, hs0, hs1] at hs
      have hs' : s ∈ ((r1 :: rs1).filterMap (rawSegmentOfRow pens)).getLast? := by
        simpa [List.filterMap_cons, hs1, List.getLast?_cons_cons] using hs
      exact ih hall_tl hlast_tl s hs'

/-- 主配置下，在共端链、双向几何与每笔严格正宽（`hpos`）的前提下，对 `segmentTrace .main pens start` 的任意第 `j` 段 `s`，
`s` 被确认破坏当且仅当存在紧随其后的下一段 `s'`，二者原笔切片首尾相接且方向相反。 -/
theorem fm33_segmentTrace_main_confirmed_iff_has_successor_of_pos (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain penLinks) (hg : ∀ d', penGeometry d' pens)
    (hpos : ∀ p ∈ pens, p.range.lo < p.range.hi)
    (j : Nat) (s : Segment P)
    (hs : (segmentTrace .main pens start)[j]? = some s) :
    s.endedBy.isSome = true ↔
      ∃ s' : Segment P,
        (segmentTrace .main pens start)[j + 1]? = some s' ∧
        s.firstPen + 3 + s.more.length = s'.firstPen ∧
        s.a.dir ≠ s'.a.dir := by
  have hwf := segmentTrace_main_wellformed pens start ch hg
  have hlast_rows : ∀ r ∈ (modelRowTrace pens start).getLast?, r.seg.endedBy = none := by
    unfold modelRowTrace
    exact modelWalk_last_unconfirmed (pens.drop start).length (start + ·) (pens.drop start)
      (Nat.le_refl _) (ch.drop start)
      (fun d' p hp => hg d' p (List.mem_of_mem_drop hp))
      (fun p hp => hpos p (List.mem_of_mem_drop hp))
  have hall_rows : ∀ r ∈ modelRowTrace pens start,
      RawSegValid pens (r.seg.firstPen, r.endVertex, r.seg.endedBy) := fun r hr =>
    modelRowTrace_rawValidAll_any_start pens start ch hg
      (r.seg.firstPen, r.endVertex, r.seg.endedBy) (List.mem_map_of_mem hr)
  have hlast_segs : ∀ x ∈ (segmentTrace .main pens start).getLast?, x.endedBy = none := by
    rw [segmentTrace_main_eq_modelSegmentTrace]
    exact filterMap_last_endedBy_none pens (modelRowTrace pens start) hall_rows hlast_rows
  set ss := segmentTrace .main pens start
  have hj_lt : j < ss.length := by
    by_contra hge
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hs
  have hss_j : ss[j] = s := by
    have h1 := List.getElem?_eq_getElem hj_lt
    rw [hs] at h1
    exact Option.some.inj h1.symm
  constructor
  · intro hend
    have hj1_lt : j + 1 < ss.length := by
      by_contra hge
      have hjeq : j = ss.length - 1 := by omega
      have hss_ne : ss ≠ [] := by
        intro hnil; rw [hnil] at hj_lt; simp at hj_lt
      have hgetLast : ss.getLast? = some s := by
        rw [List.getLast?_eq_some_getLast hss_ne]
        congr 1
        rw [List.getLast_eq_getElem hss_ne]
        simpa [hjeq] using hss_j
      have hnone := hlast_segs s hgetLast
      simp [hnone] at hend
    have hpair := List.isChain_iff_getElem.mp hwf.2.1 j hj1_lt
    refine ⟨ss[j + 1], List.getElem?_eq_getElem hj1_lt, ?_, ?_⟩
    · rw [← hss_j]; exact hpair.1
    · rw [← hss_j]; exact hpair.2
  · rintro ⟨s', hs', _, _⟩
    have hj1_lt : j + 1 < ss.length := by
      by_contra hge
      simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hs'
    have hmem_dl : s ∈ ss.dropLast := by
      have hj_dl : j < ss.dropLast.length := by simp; omega
      rw [← hss_j]
      have hget_dl : ss.dropLast[j] = ss[j] := List.getElem_dropLast hj_dl
      rw [← hget_dl]
      exact List.getElem_mem hj_dl
    exact hwf.2.2.2 s hmem_dl

end Chan.Proofs.SegmentBasics
end
