import Chan.Proofs.PenBasics
import Chan.Proofs.PenSublist
import Chan.Proofs.PenBridge

namespace ScratchRefuteOrig

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path
open Chan.Proofs.PenBasics Chan.Proofs.PenSublist Chan.Proofs.PenBridge

variable {P : Type*} [LinearOrder P]

private theorem scanFractalsFrom_center_add_one_lt :
    ∀ (idx : Nat) (xs : List (MergedBar P)) (f : LocalFractal P),
      f ∈ scanFractalsFrom idx xs →
      f.first ≥ idx ∧ f.center + 1 < idx + xs.length
  | idx, [], f, hf => by simp [scanFractalsFrom] at hf
  | idx, [_], f, hf => by simp [scanFractalsFrom] at hf
  | idx, [_, _], f, hf => by simp [scanFractalsFrom] at hf
  | idx, a :: b :: c :: rest, f, hf => by
    unfold scanFractalsFrom at hf
    split at hf
    · simp only [List.mem_cons] at hf
      rcases hf with rfl | hf
      · simp [LocalFractal.center]
        omega
      · have ih := scanFractalsFrom_center_add_one_lt (idx + 1) (b :: c :: rest) f hf
        simp at ih ⊢
        omega
    · simp only [List.mem_cons] at hf
      rcases hf with rfl | hf
      · simp [LocalFractal.center]
        omega
      · have ih := scanFractalsFrom_center_add_one_lt (idx + 1) (b :: c :: rest) f hf
        simp at ih ⊢
        omega
    · have ih := scanFractalsFrom_center_add_one_lt (idx + 1) (b :: c :: rest) f hf
      simp at ih ⊢
      omega

private theorem scanLocalFractals_center_lt {xs : List (MergedBar P)} {f : LocalFractal P}
    (hf : f ∈ scanLocalFractals xs) : f.center + 1 < xs.length := by
  have h := scanFractalsFrom_center_add_one_lt 0 xs f hf
  omega

private theorem scanFractalsFrom_middle_eq :
    ∀ (idx : Nat) (xs : List (MergedBar P)) (f : LocalFractal P),
      f ∈ scanFractalsFrom idx xs →
      ∃ (h1 : f.center - idx < xs.length) (h2 : f.center + 1 - idx < xs.length),
        xs[f.center - idx]'h1 = f.middle ∧ xs[f.center + 1 - idx]'h2 = f.right
  | idx, [], f, hf => by simp [scanFractalsFrom] at hf
  | idx, [_], f, hf => by simp [scanFractalsFrom] at hf
  | idx, [_, _], f, hf => by simp [scanFractalsFrom] at hf
  | idx, a :: b :: c :: rest, f, hf => by
    unfold scanFractalsFrom at hf
    split at hf
    · simp only [List.mem_cons] at hf
      rcases hf with rfl | hf
      · have hsub2 : idx + 1 + 1 - idx = 2 := by omega
        refine ⟨by simp [LocalFractal.center], by simp [LocalFractal.center]; omega, ?_, ?_⟩
        · simp [LocalFractal.center]
        · simp only [LocalFractal.center, hsub2]; rfl
      · have hge := (scanFractalsFrom_center_add_one_lt (idx + 1) (b :: c :: rest) f hf).1
        have ⟨h1, h2, hm, hr⟩ := scanFractalsFrom_middle_eq (idx + 1) (b :: c :: rest) f hf
        have hpos1 : f.center - idx = (f.center - (idx + 1)) + 1 := by
          simp [LocalFractal.center]; omega
        have hpos2 : f.center + 1 - idx = (f.center + 1 - (idx + 1)) + 1 := by
          simp [LocalFractal.center]; omega
        refine ⟨by simp at h1 ⊢; omega, by simp at h2 ⊢; omega, ?_, ?_⟩
        · simp only [hpos1, List.getElem_cons_succ]; exact hm
        · simp only [hpos2, List.getElem_cons_succ]; exact hr
    · simp only [List.mem_cons] at hf
      rcases hf with rfl | hf
      · have hsub2 : idx + 1 + 1 - idx = 2 := by omega
        refine ⟨by simp [LocalFractal.center], by simp [LocalFractal.center]; omega, ?_, ?_⟩
        · simp [LocalFractal.center]
        · simp only [LocalFractal.center, hsub2]; rfl
      · have hge := (scanFractalsFrom_center_add_one_lt (idx + 1) (b :: c :: rest) f hf).1
        have ⟨h1, h2, hm, hr⟩ := scanFractalsFrom_middle_eq (idx + 1) (b :: c :: rest) f hf
        have hpos1 : f.center - idx = (f.center - (idx + 1)) + 1 := by
          simp [LocalFractal.center]; omega
        have hpos2 : f.center + 1 - idx = (f.center + 1 - (idx + 1)) + 1 := by
          simp [LocalFractal.center]; omega
        refine ⟨by simp at h1 ⊢; omega, by simp at h2 ⊢; omega, ?_, ?_⟩
        · simp only [hpos1, List.getElem_cons_succ]; exact hm
        · simp only [hpos2, List.getElem_cons_succ]; exact hr
    · have hge := (scanFractalsFrom_center_add_one_lt (idx + 1) (b :: c :: rest) f hf).1
      have ⟨h1, h2, hm, hr⟩ := scanFractalsFrom_middle_eq (idx + 1) (b :: c :: rest) f hf
      have hpos1 : f.center - idx = (f.center - (idx + 1)) + 1 := by
        simp [LocalFractal.center]; omega
      have hpos2 : f.center + 1 - idx = (f.center + 1 - (idx + 1)) + 1 := by
        simp [LocalFractal.center]; omega
      refine ⟨by simp at h1 ⊢; omega, by simp at h2 ⊢; omega, ?_, ?_⟩
      · simp only [hpos1, List.getElem_cons_succ]; exact hm
      · simp only [hpos2, List.getElem_cons_succ]; exact hr

private theorem connectPivots_dropLast_has_next (r : PenRule) (bars : List (MergedBar P)) :
    ∀ (a : RetainedFractal P) (fs : List (LocalFractal P)),
      (a.pivot :: fs).IsChain (ValidPenPair r bars) →
      ∀ q ∈ (connectPivots a fs).dropLast,
        ∃ b ∈ fs, ValidPenPair r bars q.stop.pivot b
  | a, [], _, q, hq => by simp [connectPivots] at hq
  | a, [b], _, q, hq => by
    unfold connectPivots at hq
    split at hq
    · simp [connectPivots] at hq
    · simp at hq
  | a, b :: c :: rest, hch, q, hq => by
    have hch_ab : ValidPenPair r bars a.pivot b := (List.isChain_cons_cons.mp hch).1
    have hch_tail : (b :: c :: rest).IsChain (ValidPenPair r bars) := (List.isChain_cons_cons.mp hch).2
    have hch_bc : ValidPenPair r bars b c := (List.isChain_cons_cons.mp hch_tail).1
    have hsep_ab : a.pivot.kind ≠ b.kind ∧ a.pivot.first + 3 ≤ b.first := ⟨hch_ab.1, hch_ab.2.1⟩
    have hsep_bc : b.kind ≠ c.kind ∧ b.first + 3 ≤ c.first := ⟨hch_bc.1, hch_bc.2.1⟩
    unfold connectPivots at hq
    rw [dite_eq_left hsep_ab] at hq
    have hne : connectPivots ⟨b, some a.pivot, by simpa using hsep_ab⟩ (c :: rest) ≠ [] := by
      unfold connectPivots
      rw [dite_eq_left hsep_bc]
      simp
    rw [List.dropLast_cons_of_ne_nil hne, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨c, by simp, hch_bc⟩
    · obtain ⟨y, hy, hvp⟩ :=
        connectPivots_dropLast_has_next r bars ⟨b, some a.pivot, by simpa using hsep_ab⟩
          (c :: rest) hch_tail q hq
      exact ⟨y, List.mem_cons_of_mem b hy, hvp⟩

private theorem parsePens_dropLast_has_next (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy) {q : Pen P} (hq : q ∈ (parsePens r bars tie).dropLast) :
    ∃ b ∈ scanLocalFractals bars, ValidPenPair r bars q.stop.pivot b := by
  unfold parsePens at hq
  have hch := penPivots_isChain_validPenPair r bars tie
  have hsub := penPivots_subset_scanLocalFractals r bars tie
  cases hp : penPivots r bars tie with
  | nil => rw [hp] at hq; simp at hq
  | cons f fs =>
    rw [hp] at hq hch hsub
    obtain ⟨b, hb, hvp⟩ := connectPivots_dropLast_has_next r bars ⟨f, none, by simp⟩ fs hch q hq
    exact ⟨b, hsub (List.mem_cons_of_mem f hb), hvp⟩

/-- Kernel refutation of the ORIGINAL `fm32_merged_settled_pen_erased_after_delay` for ALL `k ≤ max 3 r.minMergedSpan`! -/
theorem refute_orig_merged_le_span (r : PenRule) (tie : PenTiePolicy) (k : Nat)
    (hk : k ≤ max 3 r.minMergedSpan) :
    ¬ ∃ (h : History (MergedBar P)) (i : Nat),
      IsInclusionFree h ∧ i + k < h.length ∧
      (fm32MergedSettledPenEndingAt r tie (h.take (i + k + 1)) i).isSome ∧
      fm32MergedHasPivotAt r tie (h.take (i + k + 1)) i = true ∧
      fm32MergedHasPivotAt r tie h i = false ∧
      parsePens r h tie = [] := by
  rintro ⟨h, i, _, _, hsome, _, _, _⟩
  unfold fm32MergedSettledPenEndingAt at hsome
  rw [Option.isSome_iff_exists] at hsome
  obtain ⟨q, hq⟩ := hsome
  have hmem : q ∈ (parsePens r (h.take (i + k + 1)) tie).dropLast := List.mem_of_find?_eq_some hq
  have hcen : q.stop.pivot.center = i := by
    have hp := List.find?_some hq
    simpa using hp
  obtain ⟨b, hb_scan, hvp⟩ := parsePens_dropLast_has_next r (h.take (i + k + 1)) tie hmem
  have hlt := scanLocalFractals_center_lt hb_scan
  have hlen : (h.take (i + k + 1)).length ≤ i + k + 1 := List.length_take_le _ _
  have h1 : q.stop.pivot.first + 3 ≤ b.first := hvp.2.1
  have h2 : q.stop.pivot.center + r.minMergedSpan ≤ b.center := hvp.2.2.1
  simp only [LocalFractal.center] at hcen h2 hlt
  omega

/-- Direct refutation of the universal statement (for all `k : Nat`) for ANY `P, r, tie`! -/
theorem refute_orig_merged_universal (r : PenRule) (tie : PenTiePolicy) :
    ¬ (∀ k : Nat, ∃ (h : History (MergedBar P)) (i : Nat),
      IsInclusionFree h ∧ i + k < h.length ∧
      (fm32MergedSettledPenEndingAt r tie (h.take (i + k + 1)) i).isSome ∧
      fm32MergedHasPivotAt r tie (h.take (i + k + 1)) i = true ∧
      fm32MergedHasPivotAt r tie h i = false ∧
      parsePens r h tie = []) := by
  intro hall
  exact refute_orig_merged_le_span r tie 0 (by omega) (hall 0)

/-! Now prove the same refutation for the RAW theorem! -/

private theorem klineNormalize_loop_source_chain :
    ∀ (idx : Nat) (dir : Dir) (doneRev : List (MergedBar P)) (a : MergedBar P) (bs : List (Bar P)),
      (doneRev.reverse ++ [a]).IsChain (fun x y => x.source.last < y.source.last) →
      a.source.last + 1 = idx →
      (klineNormalize.loop idx dir doneRev a bs).IsChain (fun x y => x.source.last < y.source.last) ∧
      ∀ m ∈ klineNormalize.loop idx dir doneRev a bs, m.source.last < idx + bs.length
  | idx, dir, doneRev, a, [], hch, hlast => by
    simp only [klineNormalize.loop, List.reverse_cons, List.length_nil, Nat.add_zero]
    refine ⟨hch, ?_⟩
    intro m hm
    have hlt_all : ∀ xs : List (MergedBar P),
        xs.IsChain (fun x y => x.source.last < y.source.last) →
        ∀ x ∈ xs, ∀ z, xs.getLast? = some z → x.source.last ≤ z.source.last := by
      intro xs hxs
      induction xs with
      | nil => intro _ hx; simp at hx
      | cons u us ih =>
        cases us with
        | nil =>
          intro x hx z hz
          simp at hx hz
          subst hx; subst hz; exact Nat.le_refl _
        | cons v vs =>
          intro x hx z hz
          have huv := (List.isChain_cons_cons.mp hxs).1
          have htail := (List.isChain_cons_cons.mp hxs).2
          have hz' : (v :: vs).getLast? = some z := by simpa using hz
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact Nat.le_of_lt (Nat.lt_of_lt_of_le huv (ih htail v (by simp) z hz'))
          · exact ih htail x hx z hz'
    have hle := hlt_all (doneRev.reverse ++ [a]) hch m hm a (by simp)
    omega
  | idx, dir, doneRev, a, b :: bs, hch, hlast => by
    unfold klineNormalize.loop
    split
    · -- merge case
      have hjoin : (mergePair dir a (MergedBar.singleton b idx)).source.last = idx := by
        cases dir <;> simp [mergePair, MergedBar.singleton, Span.join] <;> omega
      have hch' : (doneRev.reverse ++ [mergePair dir a (MergedBar.singleton b idx)]).IsChain
          (fun x y => x.source.last < y.source.last) := by
        have hstep : ∀ xs : List (MergedBar P),
            (xs ++ [a]).IsChain (fun x y => x.source.last < y.source.last) →
            (xs ++ [mergePair dir a (MergedBar.singleton b idx)]).IsChain
              (fun x y => x.source.last < y.source.last) := by
          intro xs
          induction xs with
          | nil => intro _; simp
          | cons u us ih =>
            cases us with
            | nil =>
              intro h1
              simp at h1 ⊢
              omega
            | cons v vs =>
              intro h1
              simp only [List.cons_append, List.isChain_cons_cons] at h1 ⊢
              exact ⟨h1.1, ih h1.2⟩
        exact hstep doneRev.reverse hch
      have ih := klineNormalize_loop_source_chain (idx + 1) dir doneRev
        (mergePair dir a (MergedBar.singleton b idx)) bs hch' (by omega)
      refine ⟨ih.1, fun m hm => ?_⟩
      have hlt := ih.2 m hm
      simp at hlt ⊢; omega
    · -- non-merge case
      have hch' : ((a :: doneRev).reverse ++ [MergedBar.singleton b idx]).IsChain
          (fun x y => x.source.last < y.source.last) := by
        simp only [List.reverse_cons, List.append_assoc]
        have hstep : ∀ xs : List (MergedBar P),
            (xs ++ [a]).IsChain (fun x y => x.source.last < y.source.last) →
            (xs ++ [a, MergedBar.singleton b idx]).IsChain
              (fun x y => x.source.last < y.source.last) := by
          intro xs
          induction xs with
          | nil =>
            intro _
            simp [MergedBar.singleton]
            omega
          | cons u us ih =>
            cases us with
            | nil =>
              intro h1
              simp [MergedBar.singleton] at h1 ⊢
              omega
            | cons v vs =>
              intro h1
              simp only [List.cons_append, List.isChain_cons_cons] at h1 ⊢
              exact ⟨h1.1, ih h1.2⟩
        exact hstep doneRev.reverse hch
      have ih := klineNormalize_loop_source_chain (idx + 1)
        (if a.range.hi < b.hi then .up else .down) (a :: doneRev)
        (MergedBar.singleton b idx) bs hch' (by simp [MergedBar.singleton])
      refine ⟨ih.1, fun m hm => ?_⟩
      have hlt := ih.2 m hm
      simp at hlt ⊢; omega

private theorem klineNormalize_source_chain (policy : InitIncludePolicy) (raw : List (Bar P)) :
    (klineNormalize policy raw).IsChain (fun x y => x.source.last < y.source.last) ∧
    ∀ m ∈ klineNormalize policy raw, m.source.last < raw.length := by
  cases raw with
  | nil => simp [klineNormalize]
  | cons x xs =>
    have h := klineNormalize_loop_source_chain 1 policy.initial [] (MergedBar.singleton x 0) xs
      (by simp) (by simp [MergedBar.singleton])
    simpa [klineNormalize, Nat.add_comm] using h

private theorem chain_strict_lt_index_gap :
    ∀ (xs : List (MergedBar P)),
      xs.IsChain (fun x y => x.source.last < y.source.last) →
      ∀ (s t : Nat) (hs : s < xs.length) (ht : t < xs.length),
        s ≤ t → xs[s].source.last + (t - s) ≤ xs[t].source.last
  | [], _, s, _, hs, _, _ => by simp at hs
  | [_], _, s, t, hs, ht, _ => by
    simp at hs ht; subst hs; subst ht; simp
  | u :: v :: vs, hch, s, t, hs, ht, hst => by
    have huv := (List.isChain_cons_cons.mp hch).1
    have htail := (List.isChain_cons_cons.mp hch).2
    cases s with
    | zero =>
      cases t with
      | zero => simp
      | succ t' =>
        have ih := chain_strict_lt_index_gap (v :: vs) htail 0 t' (by simp) (by simp at ht; omega) (Nat.zero_le _)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.sub_zero] at ih ⊢
        omega
    | succ s' =>
      cases t with
      | zero => omega
      | succ t' =>
        have ih := chain_strict_lt_index_gap (v :: vs) htail s' t' (by simp at hs; omega) (by simp at ht; omega) (by omega)
        simpa only [List.getElem_cons_succ, Nat.succ_sub_succ_eq_sub] using ih

/-- Kernel refutation of the ORIGINAL `fm32_raw_settled_pen_erased_after_delay` for ALL `k ≤ max 3 r.minMergedSpan`! -/
theorem refute_orig_raw_le_span (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (k : Nat) (hk : k ≤ max 3 r.minMergedSpan) :
    ¬ ∃ (h : History (Bar P)) (i : Nat),
      i + k < h.length ∧
      (fm32RawSettledPenEndingAtEnd policy r tie (h.take (i + k + 1)) i).isSome ∧
      fm32RawHasPivotAtEnd policy r tie (h.take (i + k + 1)) i = true ∧
      fm32RawHasPivotAtEnd policy r tie h i = false ∧
      parsePens r (klineNormalize policy h) tie = [] := by
  rintro ⟨h, i, _, hsome, _, _, _⟩
  unfold fm32RawSettledPenEndingAtEnd at hsome
  rw [Option.isSome_iff_exists] at hsome
  obtain ⟨q, hq⟩ := hsome
  let pref := h.take (i + k + 1)
  let m := klineNormalize policy pref
  have hmem : q ∈ (parsePens r m tie).dropLast := List.mem_of_find?_eq_some hq
  have hsrc : q.stop.pivot.middle.source.last = i := by
    have hp := List.find?_some hq
    simpa using hp
  obtain ⟨b, hb_scan, hvp⟩ := parsePens_dropLast_has_next r m tie hmem
  -- Also q.stop.pivot is in scanLocalFractals m
  have ha_scan : q.stop.pivot ∈ scanLocalFractals m := by
    unfold parsePens at hmem
    have hsub := penPivots_subset_scanLocalFractals r m tie
    cases hp : penPivots r m tie with
    | nil => rw [hp] at hmem; simp at hmem
    | cons f fs =>
      rw [hp] at hmem hsub
      have hmem_full : q ∈ connectPivots ⟨f, none, by simp⟩ fs := List.dropLast_subset _ hmem
      have hstop_mem : ∀ (u : RetainedFractal P) (us : List (LocalFractal P)),
          q ∈ connectPivots u us → q.stop.pivot ∈ us := by
        intro u us
        induction us generalizing u with
        | nil => intro h0; simp [connectPivots] at h0
        | cons w ws ih =>
          intro h0
          unfold connectPivots at h0
          split at h0
          · simp only [List.mem_cons] at h0
            rcases h0 with rfl | h0
            · simp
            · exact List.mem_cons_of_mem w (ih _ h0)
          · simp at h0
      exact hsub (List.mem_cons_of_mem f (hstop_mem _ _ hmem_full))
  obtain ⟨ha1, _, ha_mid, _⟩ := scanFractalsFrom_middle_eq 0 m q.stop.pivot ha_scan
  obtain ⟨_, hb2, _, hb_right⟩ := scanFractalsFrom_middle_eq 0 m b hb_scan
  simp only [Nat.sub_zero] at ha1 hb2 ha_mid hb_right
  have ⟨hch_src, hlt_src⟩ := klineNormalize_source_chain policy pref
  have hgap : q.stop.pivot.center + max 3 r.minMergedSpan ≤ b.center := by
    have h1 := hvp.2.1
    have h2 := hvp.2.2.1
    simp only [LocalFractal.center] at h2 ⊢
    omega
  have hmono := chain_strict_lt_index_gap m hch_src q.stop.pivot.center (b.center + 1) ha1 hb2 (by omega)
  rw [ha_mid, hb_right] at hmono
  have hbright_lt : b.right.source.last < pref.length := by
    apply hlt_src
    rw [← hb_right]
    exact List.getElem_mem hb2
  have hlen : pref.length ≤ i + k + 1 := List.length_take_le _ _
  omega

/-- Direct refutation of the universal RAW statement (for all `k : Nat`) for ANY `P, policy, r, tie`! -/
theorem refute_orig_raw_universal (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) :
    ¬ (∀ k : Nat, ∃ (h : History (Bar P)) (i : Nat),
      i + k < h.length ∧
      (fm32RawSettledPenEndingAtEnd policy r tie (h.take (i + k + 1)) i).isSome ∧
      fm32RawHasPivotAtEnd policy r tie (h.take (i + k + 1)) i = true ∧
      fm32RawHasPivotAtEnd policy r tie h i = false ∧
      parsePens r (klineNormalize policy h) tie = []) := by
  intro hall
  exact refute_orig_raw_le_span policy r tie 0 (by omega) (hall 0)

/-! Also kernel-verify that the REPLACEMENT statements imply `¬ DelayedCausal`! -/

private theorem delayedCausal_of_le {A B : Type*} {f : History A → Nat → B} {k d : Nat}
    (hkd : k ≤ d) (hdc : DelayedCausal f k) : DelayedCausal f d := by
  intro h i hi
  have h1 : f (h.take (i + k + 1)) i = f h i := hdc h i (by omega)
  have h2 : f ((h.take (i + d + 1)).take (i + k + 1)) i = f (h.take (i + d + 1)) i :=
    hdc (h.take (i + d + 1)) i (by rw [List.length_take]; omega)
  rw [List.take_take, Nat.min_eq_left (by omega)] at h2
  exact h2.symm.trans h1

theorem replacement_merged_implies_unbounded (r : PenRule) (tie : PenTiePolicy) (k : Nat)
    (hrep : ∃ (h : History (MergedBar P)) (i d : Nat),
      IsInclusionFree h ∧ k ≤ d ∧ i + d < h.length ∧
      (fm32MergedSettledPenEndingAt r tie (h.take (i + d + 1)) i).isSome ∧
      fm32MergedHasPivotAt r tie (h.take (i + d + 1)) i = true ∧
      fm32MergedHasPivotAt r tie h i = false ∧
      parsePens r h tie = []) :
    ¬ DelayedCausal (fm32MergedSettledPenEndingAt (P := P) r tie) k ∧
    ¬ DelayedCausal (fm32MergedHasPivotAt (P := P) r tie) k := by
  obtain ⟨h, i, d, _, hkd, hid, hsome, hpt, hpf, hnil⟩ := hrep
  refine ⟨?_, ?_⟩
  · intro hdc
    have hEq := delayedCausal_of_le hkd hdc h i hid
    have hnone : fm32MergedSettledPenEndingAt r tie h i = none := by
      simp [fm32MergedSettledPenEndingAt, hnil]
    rw [hEq, hnone] at hsome
    simp at hsome
  · intro hdc
    have hEq := delayedCausal_of_le hkd hdc h i hid
    rw [hpt, hpf] at hEq
    exact Bool.noConfusion hEq

theorem replacement_raw_implies_unbounded (policy : InitIncludePolicy) (r : PenRule)
    (tie : PenTiePolicy) (k : Nat)
    (hrep : ∃ (h : History (Bar P)) (i d : Nat),
      k ≤ d ∧ i + d < h.length ∧
      (fm32RawSettledPenEndingAtEnd policy r tie (h.take (i + d + 1)) i).isSome ∧
      fm32RawHasPivotAtEnd policy r tie (h.take (i + d + 1)) i = true ∧
      fm32RawHasPivotAtEnd policy r tie h i = false ∧
      parsePens r (klineNormalize policy h) tie = []) :
    ¬ DelayedCausal (fm32RawSettledPenEndingAtEnd (P := P) policy r tie) k ∧
    ¬ DelayedCausal (fm32RawHasPivotAtEnd (P := P) policy r tie) k := by
  obtain ⟨h, i, d, hkd, hid, hsome, hpt, hpf, hnil⟩ := hrep
  refine ⟨?_, ?_⟩
  · intro hdc
    have hEq := delayedCausal_of_le hkd hdc h i hid
    have hnone : fm32RawSettledPenEndingAtEnd policy r tie h i = none := by
      simp [fm32RawSettledPenEndingAtEnd, hnil]
    rw [hEq, hnone] at hsome
    simp at hsome
  · intro hdc
    have hEq := delayedCausal_of_le hkd hdc h i hid
    rw [hpt, hpf] at hEq
    exact Bool.noConfusion hEq

#print axioms refute_orig_merged_le_span
#print axioms refute_orig_merged_universal
#print axioms refute_orig_raw_le_span
#print axioms refute_orig_raw_universal
#print axioms replacement_merged_implies_unbounded
#print axioms replacement_raw_implies_unbounded

end ScratchRefuteOrig
