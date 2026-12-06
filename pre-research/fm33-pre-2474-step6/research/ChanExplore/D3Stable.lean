import ChanExplore.D3RawValid
import ChanExplore.ComboStable
import ChanExplore.Combo
import ChanExplore.AbsorbBStableTies
import ChanExplore.Candidates2474

namespace FM33.Audit4.D3Stable

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
open FM33 (elem fits links geometry near far liftL rightTurn fracIdx scanFractal observeBreakFractal T2 fracIdx_spec)
open FM33.Absorb (Cut Row Win sizes cutAt reduce splice? openRow confirmedRows
  pen_sep dir_next other_dir fracIdx_append skips locate_all cut_located cutAt_exists)
open FM33.Absorb.B (sweep edit reduceB shift rowAt sweep_bound sweep_start
  edit_good edit_append_prefix sweep_dichotomy sweep_good_ext
  observeBreakFractal_kind segmentOfPens_endedBy short_obs_none cutAt_take_eq
  geometry_both_of_A2 open_emptyB frac_last)
open FM33.Combo (observeBreakFractal81 breakPure81 atTime81 winner81 walkB81 traceB81)
variable {P : Type _} [LinearOrder P]

open FM33.Combo.Stable
open FM33.Combo.Variants
open FM33.Step4.D3
abbrev walkD3 := @walkBWith P _ breakPure81 reduceB1

private theorem sweep1_dichotomy (a : Pen P) (xs z : List (Pen P)) :
    sweep1 a (xs ++ z) = sweep1 a xs ∨
      let c := sweep1 a xs
      let rem := xs.drop c.extra
      rem = [] ∨ ∃ x y z', rem = [x] ∧ z = y :: z' ∧ c.head.range.contains y.range := by
  cases xs with
  | nil => exact Or.inr (Or.inl rfl)
  | cons x rs =>
    cases rs with
    | cons b bs => exact Or.inl rfl
    | nil =>
      cases z with
      | nil => exact Or.inl rfl
      | cons y zs =>
        by_cases h : a.range.contains y.range
        · exact Or.inr (Or.inr ⟨x,y,zs,rfl,rfl,h⟩)
        · exact Or.inl (by simp [sweep1,h])

private theorem sweep1_good_ext (d : Dir) (a : Pen P) (xs z : List (Pen P))
    (ch : (a :: (xs ++ z)).IsChain links) (hg : geometry d (a :: (xs ++ z))) :
    let c := sweep1 a xs
    (c.head :: (xs ++ z).drop c.extra).IsChain links ∧
    geometry d (c.head :: (xs ++ z).drop c.extra) := by
  cases xs with
  | nil => exact ⟨ch,hg⟩
  | cons x rs =>
    cases rs with
    | nil => exact ⟨ch,hg⟩
    | cons b bs => exact sweep1_good d a ((x :: b :: bs) ++ z) ch hg

private theorem d3_extract (xs ys : List (Pen P)) (w : Win P)
    (hp : xs <+: ys) (chY : ys.IsChain links) (hgY : ∀ d, geometry d ys)
    (hw : winner81 0 0 xs = some w) :
    let k := w.row.confirmIdx.getD 0
    let rawX := xs.drop (w.size + 1)
    let rawY := ys.drop (w.size + 1)
    let (qsX, hX) := reduceB1 w.cut w.row.seg.endedBy k rawX
    let (qsY, hY) := reduceB1 w.cut w.row.seg.endedBy k rawY
    (qsX <+: qsY ∧ hX = hY ∧ qsY.IsChain links ∧ ∀ d, geometry d qsY) ∨
      winner81 0 0 qsX = none := by
  have chX : xs.IsChain links := by obtain ⟨z, rfl⟩ := hp; exact (List.isChain_append.mp chY).1
  have hgX : ∀ d, geometry d xs := fun d q hq => hgY d q (hp.mem hq)
  obtain ⟨t, ht_le, hat, hmin⟩ := (FM33.Stable.inits_clock xs (atTime81 0 0) w).mp hw
  set pre := xs.take t
  have hpre_len : pre.length = t := List.length_take_of_le ht_le
  unfold atTime81 at hat
  simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure] at hat
  obtain ⟨a, hhead, hfind⟩ := hat
  obtain ⟨n, hn_mem, hcand⟩ := List.exists_of_findSome?_eq_some hfind
  simp only [sizes, List.mem_map, List.mem_range] at hn_mem
  obtain ⟨m, hm_lt, rfl⟩ := hn_mem
  set n := 3 + 2 * m
  set chunk := pre.take n
  set after := pre.drop n
  simp only [Option.bind_eq_some_iff] at hcand
  obtain ⟨r, hbrk, seg, hseg, f, hafter_h, hcut_all⟩ := hcand
  set k := after.length - 1
  have ⟨c, hcut, hw_eq⟩ : ∃ c,
      (if r = .noGap then cutAt a.dir f after.tail k else some ⟨f, 0⟩) = some c ∧
      w = ⟨⟨seg, 0 + 0 + n, some k⟩, n, c⟩ := by
    by_cases hrg : r = .noGap
    · rw [ite_eq_left hrg] at hcut_all ⊢
      simp only [Option.bind_eq_some_iff] at hcut_all
      obtain ⟨c, hc, hw'⟩ := hcut_all
      exact ⟨c, hc, (Option.some.inj hw').symm⟩
    · rw [ite_eq_right hrg] at hcut_all ⊢
      simp only [Option.bind_eq_some_iff] at hcut_all
      obtain ⟨c, hc, hw'⟩ := hcut_all
      exact ⟨c, hc, (Option.some.inj hw').symm⟩
  subst hw_eq
  have hseg_end : seg.endedBy = some r := segmentOfPens_endedBy 0 (some r) chunk seg hseg
  have hbrk_copy := hbrk
  unfold breakPure81 at hbrk_copy
  cases hlast : (stdFeatureSeq a.dir (featureSeq a.dir chunk)).getLast? with
  | none => simp [hlast] at hbrk_copy
  | some l =>
    rw [hlast] at hbrk_copy
    cases hafter_eq : after with
    | nil => simp [hafter_eq] at hbrk_copy
    | cons f' rest1 =>
      rw [hafter_eq] at hafter_h
      cases hafter_h
      cases rest1 with
      | nil => simp [hafter_eq] at hbrk_copy
      | cons s0 rest2 =>
        cases rest2 with
        | nil => simp [hafter_eq] at hbrk_copy
        | cons u0 rest =>
          rw [hafter_eq] at hbrk_copy
          dsimp only at hbrk_copy
          by_cases hgate1 : (f.dir = a.dir || s0.dir ≠ a.dir || u0.dir = a.dir ||
              !decide (overlapsList f.range [s0.range, u0.range])) = true
          · rw [ite_eq_left hgate1] at hbrk_copy; contradiction
          rw [ite_eq_right hgate1] at hbrk_copy
          by_cases hgate2 : (!advances a.dir (if a.dir = .up then l.range.hi else l.range.lo) f.start.pivot.extreme) = true
          · rw [ite_eq_left hgate2] at hbrk_copy; contradiction
          rw [ite_eq_right hgate2] at hbrk_copy
          have hf_dir : f.dir ≠ a.dir := by intro heq; apply hgate1; simp [heq]
          have hkind_eq : r = (if hasFeatureGap l (elem f chunk.length) then .secondFractal else .noGap) :=
            observeBreakFractal81_kind _ _ _ _ _ _ _ _ _ _ _ hbrk_copy
          have hafter_len : after.length = t - n := by simp [after, List.length_drop, hpre_len]
          have hk_eq : k = (s0 :: u0 :: rest).length := by simp [k, hafter_eq]
          have hnt_le : n + 3 ≤ t := by
            have : after.length = rest.length + 3 := by simp [hafter_eq]
            omega
          set rawX := xs.drop (n + 1)
          set rawY := ys.drop (n + 1)
          have hdrop_nX : xs.drop n = f :: rawX := by
            have hpre_drop : (xs.drop n).take (t - n) = f :: s0 :: u0 :: rest := by
              simpa [after, pre, List.drop_take] using hafter_eq
            cases hd : xs.drop n with
            | nil => simp [hd] at hpre_drop
            | cons f0 rest0 =>
              rw [hd] at hpre_drop
              have hsub : t - n = (t - n - 1) + 1 := by omega
              rw [hsub, List.take_succ_cons] at hpre_drop
              have hf0 : f0 = f := (List.cons.inj hpre_drop).1
              subst hf0
              have hrest0 : rest0 = rawX := by
                have := congrArg List.tail hd
                simpa [rawX, List.tail_drop] using this.symm
              rw [hrest0]
          obtain ⟨zY, hzY⟩ := hp
          have hrawY_eq : rawY = rawX ++ zY := by
            dsimp only [rawX, rawY]
            rw [← hzY]; exact List.drop_append_of_le_length (by omega)
          have hdrop_nY : ys.drop n = f :: rawY := by
            have hle_n : n ≤ xs.length := by omega
            have h1 : ys.drop n = xs.drop n ++ zY := by rw [← hzY, List.drop_append_of_le_length hle_n]
            rw [h1, hdrop_nX, List.cons_append, hrawY_eq]
          have htail_takeX : after.tail = rawX.take k := by
            have h1 : after.tail = (xs.take t).drop (n + 1) := by simp [after, pre, List.tail_drop]
            rw [h1, List.drop_take]; congr 1; omega
          have htail_takeY : after.tail = rawY.take k := by
            rw [htail_takeX, hrawY_eq, List.take_append_of_le_length]
            have hlen_x : rawX.length = xs.length - (n + 1) := List.length_drop
            omega
          have ch_fullX : (f :: rawX).IsChain links := hdrop_nX ▸ chX.drop n
          have ch_fullY : (f :: rawY).IsChain links := hdrop_nY ▸ chY.drop n
          have hg_fullX : ∀ d', geometry d' (f :: rawX) := fun d' q hq =>
            hgX d' q (List.mem_of_mem_drop (hdrop_nX.symm ▸ hq))
          have hg_fullY : ∀ d', geometry d' (f :: rawY) := fun d' q hq =>
            hgY d' q (List.mem_of_mem_drop (hdrop_nY.symm ▸ hq))
          dsimp only
          rw [hseg_end]
          by_cases hr_ng : r = .noGap
          · subst hr_ng
            rw [ite_eq_left rfl] at hcut
            have hmode_ng : (if hasFeatureGap l (elem f chunk.length) then SegTermKind.secondFractal else .noGap) = .noGap :=
              hkind_eq.symm
            rw [hmode_ng, observeBreakFractal81_noGap_eq] at hbrk_copy
            have htail_ne : after.tail ≠ [] := by simp [hafter_eq]
            set ys' := after.tail.dropLast
            set p := after.tail.getLast htail_ne
            have hys_eq : after.tail = ys' ++ [p] := (List.dropLast_append_getLast htail_ne).symm
            have hys_len : ys'.length + 1 = k := by
              have h1 := congrArg List.length hys_eq
              simp only [hafter_eq, List.tail_cons, List.length_append, List.length_cons, List.length_nil] at h1
              simp only [List.length_cons] at hk_eq
              omega
            have ch_after : (f :: (ys' ++ [p])).IsChain links := by
              rw [← hys_eq, htail_takeX]
              have : (f :: rawX).take (k + 1) = f :: rawX.take k := rfl
              exact this ▸ ch_fullX.take (k + 1)
            have hg_after : ∀ d', geometry d' (f :: (ys' ++ [p])) := by
              intro d' q hq
              rw [← hys_eq, htail_takeX] at hq
              rcases List.mem_cons.mp hq with rfl | hmem
              · exact hg_fullX d' q (by simp)
              · exact hg_fullX d' q (List.mem_cons_of_mem _ (List.mem_of_mem_take hmem))
            have hnewHit : observeBreakFractal a.dir .noGap f.start.pivot.extreme f.stop.pivot.extreme
                (chunk.length + 1) [elem f chunk.length] [] false false (ys' ++ [p]) = some .noGap := by
              have : ys' ++ [p] = s0 :: u0 :: rest := by simpa [hafter_eq] using hys_eq.symm
              rw [this]; exact hbrk_copy
            have hold : observeBreakFractal a.dir .noGap f.start.pivot.extreme f.stop.pivot.extreme
                (chunk.length + 1) [elem f chunk.length] [] false false ys' = none := by
              by_cases hshort : ys'.length ≤ 1
              · exact short_obs_none a.dir f ys' (chunk.length + 1) chunk.length
                  ((List.isChain_append.mp (show ((f :: ys') ++ [p]).IsChain links from ch_after)).1)
                  hf_dir hshort
              · cases hobs : observeBreakFractal a.dir .noGap f.start.pivot.extreme f.stop.pivot.extreme
                    (chunk.length + 1) [elem f chunk.length] [] false false ys' with
                | none => rfl
                | some r' =>
                  exfalso
                  have hr' : r' = .noGap := observeBreakFractal_kind _ _ _ _ _ _ _ _ _ _ _ hobs
                  subst hr'
                  cases hys' : ys' with
                  | nil => simp [hys'] at hshort
                  | cons s' ys1 =>
                    cases ys1 with
                    | nil => simp [hys'] at hshort
                    | cons u' rest' =>
                      have hsu : s' = s0 ∧ u' = u0 := by
                        have h1 : (s' :: u' :: rest') ++ [p] = s0 :: u0 :: rest := by
                          rw [← hys', ← hys_eq, hafter_eq]; rfl
                        simp at h1; exact ⟨h1.1, h1.2.1⟩
                      obtain ⟨rfl, rfl⟩ := hsu
                      set pre' := xs.take (t - 1)
                      have hprev_none : atTime81 0 0 pre' = none := hmin (t - 1) (by omega)
                      have hpre'_len : pre'.length = t - 1 := List.length_take_of_le (by omega)
                      have ht_ge4 : n + 4 ≤ t := by omega
                      have hpre'_head : pre'.head? = some a := by
                        have h1 : pre' = pre.take (t - 1) := by simp [pre', pre, List.take_take]
                        rw [h1]
                        cases hp0 : pre with
                        | nil => simp [hp0] at hhead
                        | cons x xs0 =>
                          rw [hp0] at hhead; cases hhead
                          have : t - 1 = (t - 2) + 1 := by omega
                          rw [this, List.take_succ_cons]; rfl
                      have hpre'_chunk : pre'.take n = chunk := by
                        simp [pre', chunk, pre, List.take_take,
                          show min n (t - 1) = n by omega, show min n t = n by omega]
                      have hpre'_drop : pre'.drop n = f :: ys' := by
                        have h1 : pre' = pre.take (t - 1) := by simp [pre', pre, List.take_take]
                        rw [h1, List.drop_take]
                        have h2 : after = f :: (ys' ++ [p]) := by
                          have := congrArg (f :: ·) hys_eq
                          simpa [hafter_eq] using this
                        have hsub : t - 1 - n = ys'.length + 1 := by omega
                        change after.take (t - 1 - n) = f :: ys'
                        rw [h2, hsub, List.take_succ_cons, List.take_append_of_le_length (le_refl _), List.take_length]
                      have hbrk' : breakPure81 a.dir chunk (f :: ys') = some .noGap := by
                        unfold breakPure81
                        rw [hlast, hys']
                        dsimp only
                        rw [ite_eq_right hgate1, ite_eq_right hgate2, hmode_ng, observeBreakFractal81_noGap_eq]
                        simpa [hys'] using hobs
                      have hn_in' : n ∈ sizes pre'.length := by
                        simp only [sizes, List.mem_map, List.mem_range]
                        exact ⟨m, by rw [hpre'_len]; omega, rfl⟩
                      have ch_ys' : (f :: ys').IsChain links :=
                        (List.isChain_append.mp (show ((f :: ys') ++ [p]).IsChain links from ch_after)).1
                      obtain ⟨c0, hc0⟩ := cutAt_exists a.dir f ys' ys'.length ch_ys' hf_dir
                      unfold atTime81 at hprev_none
                      simp only [Bind.bind, Option.bind, Pure.pure, hpre'_head] at hprev_none
                      have hfn := List.findSome?_eq_none_iff.mp hprev_none n hn_in'
                      simp only [hpre'_chunk, hpre'_drop, hbrk', hseg, List.head?_cons, List.tail_cons,
                        List.length_cons, Nat.add_sub_cancel, ite_true, hc0] at hfn
                      contradiction
            have hfrac_after : fracIdx a.dir f.start.pivot.extreme f.stop.pivot.extreme 1 after.tail = some k := by
              rw [hys_eq, ← hys_len]
              have sub : f :: ys' <+: f :: (ys' ++ [p]) := ⟨[p], rfl⟩
              have hold' := hold
              have hnew' := hnewHit
              rw [T2 a.dir f ys' (chunk.length + 1) chunk.length
                  ((List.isChain_append.mp (show ((f :: ys') ++ [p]).IsChain links from ch_after)).1)
                  (fun q h => hg_after a.dir q (sub.mem h)) hf_dir, ← fracIdx_spec a.dir _ _ 1] at hold'
              rw [T2 a.dir f _ (chunk.length + 1) chunk.length ch_after (hg_after a.dir) hf_dir,
                  ← fracIdx_spec a.dir _ _ 1] at hnew'
              obtain ⟨k0, hk0, _⟩ := Option.map_eq_some_iff.mp hnew'
              have hlast_k := frac_last a.dir _ _ 1 ys' p k0 (Option.map_eq_none_iff.mp hold') hk0
              simpa [show k0 = ys'.length + 1 by omega] using hk0
            have hfrac_X : fracIdx a.dir f.start.pivot.extreme f.stop.pivot.extreme 1 rawX = some k := by
              have hsplit : after.tail ++ rawX.drop k = rawX := by rw [htail_takeX, List.take_append_drop]
              rw [← hsplit]; exact fracIdx_append a.dir _ _ 1 k _ _ hfrac_after
            have hfrac_Y : fracIdx a.dir f.start.pivot.extreme f.stop.pivot.extreme 1 rawY = some k := by
              rw [hrawY_eq]; exact fracIdx_append a.dir _ _ 1 k _ _ hfrac_X
            have hcut_X : cutAt a.dir f rawX k = some c := cutAt_take_eq a.dir f rawX k c (htail_takeX ▸ hcut)
            have hcut_Y : cutAt a.dir f rawY k = some c := cutAt_take_eq a.dir f rawY k c (htail_takeY ▸ hcut)
            have hred_X : reduce a.dir f rawX = some c := by simp [reduce, hfrac_X, hcut_X]
            have hred_Y : reduce a.dir f rawY = some c := by simp [reduce, hfrac_Y, hcut_Y]
            obtain ⟨ch_redX, hg_redX, _⟩ := geometry_both_of_A2 a.dir f rawX c ch_fullX hg_fullX hf_dir hred_X
            obtain ⟨ch_redY, hg_redY, _⟩ := geometry_both_of_A2 a.dir f rawY c ch_fullY hg_fullY hf_dir hred_Y
            obtain ⟨preL, b', mid', sL, tL, tailX, heqX, hkL, hmL, hleL, hdirL, _, hskL, hs_not, _, hs_dir, ht_dir, ht_ne, _⟩ :=
              locate_all a.dir f rawX k ch_fullX hf_dir hfrac_X
            obtain ⟨c', hcut', hexL, hstL, hstopL⟩ := cut_located a.dir f b' rawX preL (mid' ++ sL :: tL :: tailX) k heqX hmL hleL hdirL
            rw [hcut_X] at hcut'; cases hcut'
            have hdrop_X : rawX.drop c.extra = mid' ++ sL :: tL :: tailX := by
              have h1 := congrArg (List.drop (preL.length + 1)) heqX
              simpa [hexL, List.drop_append, List.drop_eq_nil_of_le (show preL.length ≤ preL.length + 1 by omega)] using h1
            have hex_le_X : c.extra ≤ rawX.length := by
              have hlen := congrArg List.length heqX
              simp at hlen; omega
            have hdrop_Y : rawY.drop c.extra = mid' ++ sL :: tL :: (tailX ++ zY) := by
              rw [hrawY_eq, List.drop_append_of_le_length hex_le_X, hdrop_X]
              simp [List.append_assoc]
            have hpref_len : (c.head :: mid' ++ [sL]).length = k - c.extra := by simp; omega
            have happ_X : c.apply rawX = (c.head :: mid' ++ [sL]) ++ tL :: tailX := by
              simp [Cut.apply, hdrop_X, List.append_assoc]
            have happ_Y : c.apply rawY = (c.head :: mid' ++ [sL]) ++ tL :: (tailX ++ zY) := by
              simp [Cut.apply, hdrop_Y, List.append_assoc]
            have hed_X : edit1 (k - c.extra) (c.apply rawX) =
                ((c.head :: mid' ++ [sL]) ++ (sweep1 tL tailX).apply tailX, (sweep1 tL tailX).extra) := by
              rw [happ_X, ← hpref_len]; exact edit1_append (c.head :: mid' ++ [sL]) tL tailX
            have hed_Y : edit1 (k - c.extra) (c.apply rawY) =
                ((c.head :: mid' ++ [sL]) ++ (sweep1 tL (tailX ++ zY)).apply (tailX ++ zY), (sweep1 tL (tailX ++ zY)).extra) := by
              rw [happ_Y, ← hpref_len]; exact edit1_append (c.head :: mid' ++ [sL]) tL (tailX ++ zY)
            simp only [Option.getD_some, reduceB1, ite_true]
            rcases sweep1_dichotomy tL tailX zY with hsame | hrem_case
            · left
              have hqsY_ch : (edit1 (k - c.extra) (c.apply rawY)).1.IsChain links :=
                (edit1_good .up (k - c.extra) (c.apply rawY) ch_redY (hg_redY .up)).1
              have hqsY_hg : ∀ d', geometry d' (edit1 (k - c.extra) (c.apply rawY)).1 := fun d' =>
                (edit1_good d' (k - c.extra) (c.apply rawY) ch_redY (hg_redY d')).2.1
              refine ⟨?_, ?_, hqsY_ch, hqsY_hg⟩
              · rw [hed_X, hed_Y, hsame]
                dsimp only [Cut.apply]
                rw [List.drop_append_of_le_length (sweep1_bound tL tailX)]
                exact ⟨zY, by simp [List.append_assoc]⟩
              · rw [hed_X, hed_Y, hsame]
            · right
              rw [hed_X]
              dsimp only [Cut.apply]
              set sw := sweep1 tL tailX
              have hqsX_eq : (c.head :: mid' ++ [sL]) ++ sw.head :: tailX.drop sw.extra =
                  c.head :: (mid' ++ sL :: sw.head :: tailX.drop sw.extra) := by simp [List.append_assoc]
              rw [hqsX_eq]
              have hqsX_ch : (c.head :: (mid' ++ sL :: sw.head :: tailX.drop sw.extra)).IsChain links := by
                have := (edit1_good .up (k - c.extra) (c.apply rawX) ch_redX (hg_redX .up)).1
                rw [hed_X] at this
                simpa [Cut.apply, List.append_assoc] using this
              have hqsX_hg : ∀ d', geometry d' (c.head :: (mid' ++ sL :: sw.head :: tailX.drop sw.extra)) := by
                intro d'
                have := (edit1_good d' (k - c.extra) (c.apply rawX) ch_redX (hg_redX d')).2.1
                rw [hed_X] at this
                simpa [Cut.apply, List.append_assoc] using this
              have hch_tY : (tL :: (tailX ++ zY)).IsChain links := by
                rw [happ_Y] at ch_redY
                exact (List.isChain_append.mp ch_redY).2.1
              have hhg_tY : geometry a.dir (tL :: (tailX ++ zY)) := by
                intro q hq rev
                rw [happ_Y] at hg_redY
                exact hg_redY a.dir q (List.mem_append_right _ hq) rev
              have hsw_start : sw.head.start = tL.start := sweep1_start tL tailX
              have hsw_dir : sw.head.dir ≠ a.dir := by simpa only [Pen.dir, hsw_start] using ht_dir
              have hc_dir : c.head.dir ≠ a.dir := by simpa only [Pen.dir, hstL] using hf_dir
              have hs_sw_stop : sL.stop.pivot = sw.head.start.pivot := by
                rw [hsw_start]
                have h1 : (b' :: (mid' ++ sL :: tL :: tailX)).IsChain links :=
                  (List.isChain_append.mp (heqX ▸ ch_fullX)).2.1
                have h2 : (sL :: tL :: tailX).IsChain links :=
                  (List.isChain_append.mp (show ((b' :: mid') ++ (sL :: tL :: tailX)).IsChain links from h1)).2.1
                exact (List.isChain_cons_cons.mp h2).1
              have hrem_prop : tailX.drop sw.extra = [] ∨
                  ∃ x, tailX.drop sw.extra = [x] ∧ x.dir = a.dir ∧
                    advances a.dir sw.head.start.pivot.extreme x.stop.pivot.extreme = false := by
                rcases hrem_case with hnil | ⟨x, y, z', hrem1, hz_eq, hinc⟩
                · exact Or.inl hnil
                · right
                  refine ⟨x, hrem1, ?_, ?_⟩
                  · obtain ⟨hch_ext, _⟩ := sweep1_good_ext a.dir tL tailX zY hch_tY hhg_tY
                    have hdrop_ext : (tailX ++ zY).drop sw.extra = x :: y :: z' := by
                      rw [List.drop_append_of_le_length (sweep1_bound tL tailX), hrem1, hz_eq]; rfl
                    rw [hdrop_ext] at hch_ext
                    exact other_dir (dir_next (List.isChain_cons_cons.mp hch_ext).1) hsw_dir
                  · obtain ⟨hch_ext, hhg_ext⟩ := sweep1_good_ext a.dir tL tailX zY hch_tY hhg_tY
                    have hdrop_ext : (tailX ++ zY).drop sw.extra = x :: y :: z' := by
                      rw [List.drop_append_of_le_length (sweep1_bound tL tailX), hrem1, hz_eq]; rfl
                    rw [hdrop_ext] at hch_ext hhg_ext
                    obtain ⟨hcX_x, hx_yz⟩ := List.isChain_cons_cons.mp hch_ext
                    obtain ⟨hx_y, _⟩ := List.isChain_cons_cons.mp hx_yz
                    have hx_d := other_dir (dir_next hcX_x) hsw_dir
                    have hy_opp : y.dir ≠ a.dir := by simpa [hx_d, ne_comm] using dir_next hx_y
                    have hfit_sw := hhg_ext sw.head List.mem_cons_self hsw_dir
                    have hfit_y := hhg_ext y (by simp) hy_opp
                    change x.stop.pivot = y.start.pivot at hx_y
                    have hnx := hfit_sw.1
                    have hny := hfit_y.1
                    rw [← hx_y] at hny
                    cases hd : a.dir <;>
                      (simp only [hd, near, advances, Bar.contains, ite_true, ite_false, reduceCtorEq] at hnx hny hinc ⊢; grind)
              exact rewrite_tail_no_winner81 a.dir f.start.pivot.extreme c.head mid' sL sw.head (tailX.drop sw.extra)
                hc_dir hs_dir hsw_dir hs_sw_stop hs_not (by rw [hsw_start]; exact ht_ne)
                (by rw [hstopL]; exact hskL) hrem_prop hqsX_ch hqsX_hg
          · left
            have hne : some r ≠ some .noGap := fun h => hr_ng (Option.some.inj h)
            rw [ite_eq_right hr_ng] at hcut
            cases hcut
            simp only [Option.getD_some, reduceB1, ite_eq_right hne, Cut.apply, List.drop_zero]
            exact ⟨⟨zY, by simp [hrawY_eq]⟩, trivial, ch_fullY, hg_fullY⟩

/-- `walkD3` 的一般延拓稳定定理：不要求无并列，仅需共端链与双向几何。 -/
theorem walkD3_stable (pos : Nat → Nat) {xs ys : List (Pen P)} (f g : Nat)
    (hp : xs <+: ys) (hf : f ≤ g)
    (chY : ys.IsChain links) (hgY : ∀ d, geometry d ys) :
    confirmedRows (walkD3 pos xs f) <+: confirmedRows (walkD3 pos ys g) := by
  induction f generalizing xs ys pos g with
  | zero => simp [walkD3, walkBWith, confirmedRows]
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      cases hx : winner81 0 0 xs with
      | none => simp only [walkD3, walkBWith, winnerWith_combo, hx, open_emptyB, List.nil_prefix]
      | some w =>
        have ip : xs.inits <+: ys.inits := by obtain ⟨z, rfl⟩ := hp; simp
        have hy : winner81 0 0 ys = some w := ip.findSome?_eq_some hx
        have hstep := d3_extract xs ys w hp chY hgY hx
        dsimp only at hstep
        let k := w.row.confirmIdx.getD 0
        let rawX := xs.drop (w.size + 1)
        let rawY := ys.drop (w.size + 1)
        let red := reduceB1 w.cut w.row.seg.endedBy k
        let pos' := shift pos w.size w.cut.extra (k - w.cut.extra)
        have tail : confirmedRows (walkD3 (pos' (red rawX).2) (red rawX).1 f) <+:
            confirmedRows (walkD3 (pos' (red rawY).2) (red rawY).1 g) := by
          rcases hstep with ⟨hpr, heq, ch', hg'⟩ | hnowin
          · rw [heq]
            exact ih _ _ hpr (by omega) ch' hg'
          · cases f with
            | zero => simp [walkD3, walkBWith, confirmedRows]
            | succ f' =>
              change confirmedRows (walkD3 _ (reduceB1 w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) (xs.drop (w.size + 1))).1 (f' + 1)) <+: _
              rw [walkD3, walkBWith, winnerWith_combo, hnowin]
              simp only [open_emptyB, List.nil_prefix]
        simp only [walkD3, walkBWith, winnerWith_combo, hx, hy, confirmedRows, List.filter_cons]
        obtain ⟨z, hz⟩ := tail
        split <;> exact ⟨z, by simpa only [confirmedRows, pos', red, rawX, rawY, k, List.cons_append, List.cons.injEq, true_and] using hz⟩

/-- 组合候选延拓稳定主定理（截断前缀形式）：允许任意并列，仅需共端链与双向几何。 -/
theorem d3_stable (pens : List (Pen P)) (k start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d, geometry d pens) :
    confirmedRows (traceD3 (pens.take k) start) <+: confirmedRows (traceD3 pens start) := by
  have hp := (List.take_prefix k pens).drop start
  exact walkD3_stable _ _ _ hp hp.length_le (ch.drop start)
    (fun d p hmem => hg d p (List.mem_of_mem_drop hmem))

/-- 组合候选延拓稳定主定理（末尾追加形式，对应原文 `071:38`「线段的划分，都是可以当下完成的」）。 -/
theorem d3_stable_append (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d, geometry d (pens ++ extra)) :
    confirmedRows (traceD3 pens start) <+: confirmedRows (traceD3 (pens ++ extra) start) := by
  have h := d3_stable (pens ++ extra) pens.length start ch hg
  simpa [List.take_left] using h


#print axioms d3_stable
#print axioms d3_stable_append
end FM33.Audit4.D3Stable
