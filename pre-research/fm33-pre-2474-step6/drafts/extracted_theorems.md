### `ChanExplore/SegLandBase.lean`

```lean
theorem cutAtLand_eq_cutAtTieBase {Q : Type} [LinearOrder Q]
    (d : Dir) (f : Pen Q) (xs : List (Pen Q)) (k : Nat) :
    cutAtLand d f xs k = cutAtTieBase d f xs k

theorem atTimeLand_eq_atTimeTieBase {Q : Type} [LinearOrder Q]
    (i carry : Nat) (ps : List (Pen Q)) :
    atTimeLand i carry ps = atTimeTieBase i carry ps

theorem walkLand_eq_walkTieBase {Q : Type} [LinearOrder Q]
    (pos : Nat → Nat) (ps : List (Pen Q)) (fuel : Nat) :
    walkLand pos ps fuel = walkTieBase pos ps fuel

theorem traceSegLand_eq_v12b {Q : Type} [LinearOrder Q] (pens : List (Pen Q)) (start : Nat) :
    traceSegLand pens start = traceV12b pens start

theorem runSegLand_eq_v12b {Q : Type} [LinearOrder Q] (pens : List (Pen Q)) (start : Nat) :
    runSegLand pens start = runV12b pens start

theorem observeTieBase_noGap_eq_scanLand (d : Dir) (f : Pen P) (xs : List (Pen P)) (i j : Nat)
    (hc : (f :: xs).IsChain links) (hg : geometry d (f :: xs)) (hr : f.dir ≠ d) :
    observeTieBase d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs =
      scanLand d f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme xs

theorem observeTieBase_kind (d : Dir) (kind : SegTermKind) (tip base : P) (i : Nat)
    (u v : List (FeatureElem P)) (ft st : Bool) (xs : List (Pen P)) (r : SegTermKind)
    (h : observeTieBase d kind tip base i u v ft st xs = some r) : r = kind

theorem locate_land_all (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat)
    (ch : (f :: xs).IsChain links) (hr : f.dir ≠ d)
    (hit : landIdx d f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 xs = some k) :
    ∃ (pre : List (Pen P)) (b' : Pen P) (mid' : List (Pen P)) (s t : Pen P) (tail : List (Pen P)),
      f :: xs = pre ++ b' :: (mid' ++ s :: t :: tail) ∧
      k = pre.length + mid'.length + 2 ∧
      markTieBase d f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k) = pre.length ∧
      f.start.pivot.first ≤ b'.start.pivot.first ∧
      b'.dir = f.dir ∧
      (b' = f ∨ advances d f.start.pivot.extreme b'.stop.pivot.extreme = false) ∧
      skips d f.start.pivot.extreme b'.stop.pivot.extreme mid' ∧
      advances d f.start.pivot.extreme s.stop.pivot.extreme = false ∧
      advances d f.start.pivot.extreme t.stop.pivot.extreme = false ∧
      s.dir = d ∧ t.dir ≠ d ∧
      ((t.start.pivot.extreme ≠ f.start.pivot.extreme ∧ advances d.flip b'.stop.pivot.extreme t.stop.pivot.extreme = true) ∨
       (t.start.pivot.extreme = f.start.pivot.extreme ∧ advances d.flip f.stop.pivot.extreme t.stop.pivot.extreme = true))

theorem walkLand_fuel_indep (pos : Nat → Nat) (ps : List (Pen P)) (f1 f2 : Nat)
    (h1 : ps.length ≤ f1) (h2 : ps.length ≤ f2) :
    walkLand pos ps f1 = walkLand pos ps f2

theorem segLand_deterministic (pens : List (Pen P)) (start fuel : Nat)
    (hf : (pens.drop start).length ≤ fuel) :
    walkLand (start + ·) (pens.drop start) fuel = traceSegLand pens start

theorem segLand_wellformed (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    let rs

```

### `ChanExplore/SegLand.lean`

```lean
theorem rewrite_tail_no_winner_land (d : Dir) (tip : P) (u0 : Pen P) (mid : List (Pen P))
    (s cX : Pen P) (rem : List (Pen P))
    (hu : u0.dir ≠ d) (hs : s.dir = d) (hcX : cX.dir ≠ d)
    (hs_stop : s.stop.pivot = cX.start.pivot)
    (hs_not : advances d tip s.stop.pivot.extreme = false)
    (hsk : skips d tip u0.stop.pivot.extreme mid)
    (hrem : rem = [] ∨ ∃ x, rem = [x] ∧ x.dir = d ∧ advances d cX.start.pivot.extreme x.stop.pivot.extreme = false)
    (ch : (u0 :: (mid ++ s :: cX :: rem)).IsChain links)
    (hg : ∀ d', geometry d' (u0 :: (mid ++ s :: cX :: rem))) :
    winnerLand 0 0 (u0 :: (mid ++ s :: cX :: rem)) = none

theorem walkLand_stable (pos : Nat → Nat) {xs ys : List (Pen P)} (f g : Nat)
    (hp : xs <+: ys) (hf : f ≤ g)
    (chY : ys.IsChain links) (hgY : ∀ d, geometry d ys) :
    confirmedRows (walkLand pos xs f) <+: confirmedRows (walkLand pos ys g)

theorem segLand_stable (pens : List (Pen P)) (k start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d, geometry d pens) :
    confirmedRows (traceSegLand (pens.take k) start) <+: confirmedRows (traceSegLand pens start)

theorem segLand_stable_append (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d, geometry d (pens ++ extra)) :
    confirmedRows (traceSegLand pens start) <+: confirmedRows (traceSegLand (pens ++ extra) start)

theorem segLand_stable_endpoints (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d, geometry d (pens ++ extra)) :
    projRows (confirmedRows (traceSegLand pens start)) <+:
      projRows (confirmedRows (traceSegLand (pens ++ extra) start))

theorem segLand_rawValidAll (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    RawValidAll pens (runSegLand pens start)

theorem segLand_rawValid (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    RawValid pens (runSegLand pens start)

theorem v12b_deterministic (pens : List (Pen Q)) (start fuel : Nat)
    (hf : (pens.drop start).length ≤ fuel) :
    FM33.Step5.walkTieBase (start + ·) (pens.drop start) fuel = traceV12b pens start

theorem v12b_wellformed (pens : List (Pen Q)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    let rs

theorem v12b_rawValidAll (pens : List (Pen Q)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    RawValidAll pens (runV12b pens start)

theorem v12b_rawValid (pens : List (Pen Q)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    RawValid pens (runV12b pens start)

theorem v12b_stable (pens : List (Pen Q)) (k start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d, geometry d pens) :
    confirmedRows (traceV12b (pens.take k) start) <+: confirmedRows (traceV12b pens start)

theorem v12b_stable_append (pens extra : List (Pen Q)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d, geometry d (pens ++ extra)) :
    confirmedRows (traceV12b pens start) <+: confirmedRows (traceV12b (pens ++ extra) start)

```

### `ChanExplore/SegLandMain.lean`

```lean
theorem rawSegmentOfRowLand_of_valid (pens : List (Pen P)) (r : Row P)
    (hv : RawSegValid pens (rowProjLand r)) :
    ∃ s : Segment P,
      rawSegmentOfRowLand pens r = some s ∧
      s.firstPen = r.seg.firstPen ∧
      s.firstPen + 3 + s.more.length = r.endVertex ∧
      s.endedBy = r.seg.endedBy ∧
      s.a :: s.b :: s.c :: s.more = rawSlice pens r.seg.firstPen r.endVertex ∧
      s.penSpan.first = r.seg.firstPen ∧
      s.penSpan.last + 1 = r.endVertex

theorem segLandTrace_proj_eq (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length) :
    projSegs (segLandTrace pens start) = runSegLand pens start

theorem segLandTrace_length_eq (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length) :
    (segLandTrace pens start).length = (traceSegLand pens start).length

theorem segLandTrace_segment_fields (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length) :
    ∀ s ∈ segLandTrace pens start,
      let slice

theorem segLandTrace_toSeg_extrema (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length) :
    ∀ s ∈ segLandTrace pens start,
      let slice

theorem segLandTrace_wellformed (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length) :
    let ss

theorem segLandTrace_confirmed_stable (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d', geometry d' (pens ++ extra))
    (hs : start ≤ pens.length) :
    ((segLandTrace pens start).filter fun s => s.endedBy.isSome) <+:
      ((segLandTrace (pens ++ extra) start).filter fun s => s.endedBy.isSome)

theorem segLandTrace_deterministic (pens : List (Pen P)) (start fuel : Nat)
    (hf : (pens.drop start).length ≤ fuel) :
    (walkLand (start + ·) (pens.drop start) fuel).filterMap (rawSegmentOfRowLand pens) =
      segLandTrace pens start

```

### `ChanExplore/SegLandRelations.lean`

```lean
theorem step_confirm_strength (d : Dir) (tip base L : P) (p : Pen P)
    (hL : advances d.flip base L = false) :
    let e

theorem scanLand_eq_scanTieL_of_noTieInGap (d : Dir) (tip base L : P) (xs : List (Pen P))
    (hL : advances d.flip base L = false)
    (hnt : NoTieInGap d tip base L xs) :
    scanLand d tip base L xs = scanTieL d tip L xs

theorem observeTieBase_noGap_eq_observeTieL_of_noTieInGap (d : Dir) (f : Pen P) (xs : List (Pen P))
    (i j : Nat) (hc : (f :: xs).IsChain links) (hg : geometry d (f :: xs)) (hr : f.dir ≠ d)
    (hnt : NoTieInGap d f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme xs) :
    observeTieBase d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs =
      observeTieL d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs

theorem markTieBase_eq_markTieL_of_noTieInGap (d : Dir) (tip base L : P) (i last : Nat)
    (xs : List (Pen P))
    (hL : advances d.flip base L = false)
    (hnoAbort : ∀ p ∈ xs, advances d tip p.stop.pivot.extreme = false)
    (hnt : NoTieInGap d tip base L xs) :
    markTieBase d tip base L i last xs = markTieL d L i last xs

theorem scanLand_eq_scanMain_of_noNonTieInGap (d : Dir) (tip base L : P) (xs : List (Pen P))
    (hL : advances d.flip base L = false)
    (hnt : NoNonTieInGap d tip base L xs) :
    scanLand d tip base L xs = scanMain d tip base xs

theorem observeTieBase_noGap_eq_main_of_allTies (d : Dir) (f : Pen P) (xs : List (Pen P))
    (i j : Nat) (hc : (f :: xs).IsChain links) (hg : geometry d (f :: xs)) (hr : f.dir ≠ d)
    (hties : AllRevStartAtTip d f.start.pivot.extreme xs) :
    observeTieBase d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs =
      observeBreak d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs

theorem main_hasInclusion_iff_bar_contains (a b : Bar P) :
    hasInclusion a b ↔ (a.lo ≤ b.lo ∧ b.hi ≤ a.hi) ∨ (b.lo ≤ a.lo ∧ a.hi ≤ b.hi)

theorem sweep1_uses_bar_contains (a x b : Pen P) (bs : List (Pen P)) :
    (a.range.contains b.range → hasInclusion a.range b.range) ∧
    (sweep1 a (x :: b :: bs) =
      if a.range.lo ≤ b.range.lo ∧ b.range.hi ≤ a.range.hi then
        match splice? a b with
        | some g => ⟨g, 2⟩
        | none => ⟨a, 0⟩
      else ⟨a, 0⟩)

theorem sweep1_eq_sweep1Strict_of_noBoundaryEq (a : Pen P) (xs : List (Pen P))
    (h : NoBoundaryEqAt a xs) :
    sweep1 a xs = sweep1Strict a xs

theorem traceSegLand_eq_strict_of_noBoundaryEq (pens : List (Pen P)) (start : Nat)
    (h : NoStrictConfirmDiffPath (pens.drop start) (pens.drop start).length) :
    traceSegLand pens start = traceSegLandStrict pens start

theorem runSegLand_eq_strict_of_noBoundaryEq (pens : List (Pen P)) (start : Nat)
    (h : NoStrictConfirmDiffPath (pens.drop start) (pens.drop start).length) :
    runSegLand pens start = runSegLandStrict pens start

theorem sweep1_eq_sweep_of_noSecondContain (a : Pen P) (xs : List (Pen P))
    (h : NoSecondContainAt a xs) :
    sweep1 a xs = sweep a xs

theorem traceSegLand_eq_sweep_of_noSecondContain (pens : List (Pen P)) (start : Nat)
    (h : NoSecondContainPath (pens.drop start) (pens.drop start).length) :
    traceSegLand pens start = traceSegLandSweep pens start

theorem runSegLand_eq_sweep_of_noSecondContain (pens : List (Pen P)) (start : Nat)
    (h : NoSecondContainPath (pens.drop start) (pens.drop start).length) :
    runSegLand pens start = runSegLandSweep pens start

theorem breakTieBase_eq_segmentBreak_main (d : Dir) (before after : List (Pen P))
    (hch : after.IsChain links) (hg : geometry d after)
    (hnd : CandNoBreakDiffLand d before after) :
    breakTieBase d before after = segmentBreak .main d before after

theorem segLandTrace_eq_main_of_agreePath (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length)
    (hap : AgreePathLand (pens.drop start) (pens.drop start).length) :
    segLandTrace pens start = segmentTrace .main pens start

theorem segLandTrace_eq_main_of_globalAgree (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length)
    (hga : GlobalAgreeLand pens) :
    segLandTrace pens start = segmentTrace .main pens start

theorem runSegLand_eq_main_of_agreePath (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length)
    (hap : AgreePathLand (pens.drop start) (pens.drop start).length) :
    runSegLand pens start = runC1 pens start

```

### `ChanExplore/SegLandPatchEquiv.lean`

```lean
theorem patched_segmentBreak_eq_base_of_ne_main (cfg : SegRuleConfig) (h : cfg ≠ .main)
    (d : Dir) (before after : List (Pen P)) :
    segmentBreak cfg d before after = Chan.Defs.Base.segmentBreak cfg d before after

theorem patched_nextSegment_eq_base_of_ne_main (cfg : SegRuleConfig) (h : cfg ≠ .main)
    (i : Nat) (pens : List (Pen P)) :
    nextSegment cfg i pens = Chan.Defs.Base.nextSegment cfg i pens

theorem patched_segmentTrace_eq_base_of_ne_main (cfg : SegRuleConfig) (h : cfg ≠ .main)
    (pens : List (Pen P)) (start : Nat) :
    segmentTrace cfg pens start = Chan.Defs.Base.segmentTrace cfg pens start

theorem patched_parseSegments_eq_base_of_ne_main (cfg : SegRuleConfig) (h : cfg ≠ .main)
    (pens : List (Pen P)) (start : Nat) :
    parseSegments cfg pens start = Chan.Defs.Base.parseSegments cfg pens start

theorem patched_three_nonmain_arms_unchanged (pens : List (Pen P)) (start : Nat) :
    (segmentTrace ⟨.thirdPenBreaksFirst, .extremeVertex⟩ pens start =
      Chan.Defs.Base.segmentTrace ⟨.thirdPenBreaksFirst, .extremeVertex⟩ pens start ∧
     parseSegments ⟨.thirdPenBreaksFirst, .extremeVertex⟩ pens start =
      Chan.Defs.Base.parseSegments ⟨.thirdPenBreaksFirst, .extremeVertex⟩ pens start) ∧
    (segmentTrace ⟨.anyThreePens, .eachTurningPoint⟩ pens start =
      Chan.Defs.Base.segmentTrace ⟨.anyThreePens, .eachTurningPoint⟩ pens start ∧
     parseSegments ⟨.anyThreePens, .eachTurningPoint⟩ pens start =
      Chan.Defs.Base.parseSegments ⟨.anyThreePens, .eachTurningPoint⟩ pens start) ∧
    (segmentTrace ⟨.anyThreePens, .extremeVertex⟩ pens start =
      Chan.Defs.Base.segmentTrace ⟨.anyThreePens, .extremeVertex⟩ pens start ∧
     parseSegments ⟨.anyThreePens, .extremeVertex⟩ pens start =
      Chan.Defs.Base.parseSegments ⟨.anyThreePens, .extremeVertex⟩ pens start)

theorem patched_segmentBreak_main_eq_breakTieBase (d : Dir) (before after : List (Pen P)) :
    segmentBreak .main d before after = FM33.Step5.breakTieBase d before after

theorem patched_segmentTrace_main_eq_segLandTrace (pens : List (Pen P)) (start : Nat) :
    segmentTrace .main pens start = FM33.SegLand.Main.segLandTrace pens start

theorem patched_parseSegments_main_eq_segLandParseSegments (pens : List (Pen P)) (start : Nat) :
    parseSegments .main pens start = FM33.SegLand.Main.segLandParseSegments pens start

theorem patched_main_segment_fields (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain FM33.links) (hg : ∀ d', FM33.geometry d' pens) (hs : start ≤ pens.length) :
    ∀ s ∈ segmentTrace .main pens start,
      let slice

theorem patched_main_toSeg_extrema (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain FM33.links) (hg : ∀ d', FM33.geometry d' pens) (hs : start ≤ pens.length) :
    ∀ s ∈ segmentTrace .main pens start,
      let slice

theorem patched_main_wellformed (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain FM33.links) (hg : ∀ d', FM33.geometry d' pens) (hs : start ≤ pens.length) :
    let ss

theorem patched_main_confirmed_stable (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain FM33.links)
    (hg : ∀ d', FM33.geometry d' (pens ++ extra))
    (hs : start ≤ pens.length) :
    ((segmentTrace .main pens start).filter fun s => s.endedBy.isSome) <+:
      ((segmentTrace .main (pens ++ extra) start).filter fun s => s.endedBy.isSome)

theorem patched_main_deterministic (pens : List (Pen P)) (start : Nat) :
    ∀ fuel ≥ (pens.drop start).length,
      segmentTrace.walkMain pens (start + ·) (pens.drop start) fuel = segmentTrace .main pens start

```

### `ChanTest/Step6Verify.lean`

```lean
theorem segLand_nine_sourced_cells :
    projSegs (segLandTrace q79_upper     0) = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] ∧
    projSegs (segLandTrace q79_lower     0) = [(0, 3, some .noGap), (3, 10, none)] ∧
    projSegs (segLandTrace q79_lower_mod 0) = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] ∧
    projSegs (segLandTrace q81_1a 0) = [(0, 9, none)] ∧
    projSegs (segLandTrace q81_2a 0) = [(0, 9, none)] ∧
    projSegs (segLandTrace q81_1d 0) = [(0, 9, none)] ∧
    projSegs (segLandTrace q81_2d 0) = [(0, 9, none)] ∧
    projSegs (segLandTrace q81_1g 0) = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] ∧
    projSegs (segLandTrace q81_2g 0) = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]

theorem segLand_all26_eq_d3 :
    projSegs (segLandTrace q79_upper     0) = runD3 q79_upper     0 ∧
    projSegs (segLandTrace q79_lower     0) = runD3 q79_lower     0 ∧
    projSegs (segLandTrace q79_lower_mod 0) = runD3 q79_lower_mod 0 ∧
    projSegs (segLandTrace q79_upper_nt1 0) = runD3 q79_upper_nt1 0 ∧
    projSegs (segLandTrace q79_upper_nt2 0) = runD3 q79_upper_nt2 0 ∧
    projSegs (segLandTrace q81_1a 0) = runD3 q81_1a 0 ∧ projSegs (segLandTrace q81_1b 0) = runD3 q81_1b 0 ∧ projSegs (segLandTrace q81_1c 0) = runD3 q81_1c 0 ∧
    projSegs (segLandTrace q81_1d 0) = runD3 q81_1d 0 ∧ projSegs (segLandTrace q81_1e 0) = runD3 q81_1e 0 ∧ projSegs (segLandTrace q81_1f 0) = runD3 q81_1f 0 ∧
    projSegs (segLandTrace q81_1g 0) = runD3 q81_1g 0 ∧ projSegs (segLandTrace q81_1h 0) = runD3 q81_1h 0 ∧ projSegs (segLandTrace q81_1i 0) = runD3 q81_1i 0 ∧
    projSegs (segLandTrace q81_2a 0) = runD3 q81_2a 0 ∧ projSegs (segLandTrace q81_2b 0) = runD3 q81_2b 0 ∧ projSegs (segLandTrace q81_2c 0) = runD3 q81_2c 0 ∧
    projSegs (segLandTrace q81_2d 0) = runD3 q81_2d 0 ∧ projSegs (segLandTrace q81_2e 0) = runD3 q81_2e 0 ∧ projSegs (segLandTrace q81_2f 0) = runD3 q81_2f 0 ∧
    projSegs (segLandTrace q81_2g 0) = runD3 q81_2g 0 ∧ projSegs (segLandTrace q81_2h 0) = runD3 q81_2h 0 ∧ projSegs (segLandTrace q81_2i 0) = runD3 q81_2i 0 ∧
    projSegs (segLandTrace q78_52 0) = runD3 q78_52 0 ∧ projSegs (segLandTrace q67_28_up 0) = runD3 q67_28_up 0 ∧
    projSegs (segLandTrace q67_28_down 0) = runD3 q67_28_down 0

theorem score_r2_segLand :
    scoreR2_drawn4 (fun ps => projSegs (segLandTrace ps 0)) = 4 ∧
    scoreR2_textMod5 (fun ps => projSegs (segLandTrace ps 0)) = 5 ∧
    scoreR2_rest17 (fun ps => projSegs (segLandTrace ps 0)) = 17 ∧
    scoreAll26GradeAB (fun ps => projSegs (segLandTrace ps 0)) = 26

theorem score_r2_segLandStrict :
    scoreR2_drawn4 (runSegLandStrict · 0) = 4 ∧
    scoreR2_textMod5 (runSegLandStrict · 0) = 5 ∧
    scoreR2_rest17 (runSegLandStrict · 0) = 17 ∧
    scoreAll26GradeAB (runSegLandStrict · 0) = 26

theorem score_r2_segLandSweep :
    scoreR2_drawn4 (runSegLandSweep · 0) = 4 ∧
    scoreR2_textMod5 (runSegLandSweep · 0) = 5 ∧
    scoreR2_rest17 (runSegLandSweep · 0) = 17 ∧
    scoreAll26GradeAB (runSegLandSweep · 0) = 26

theorem segLand_lesson79_actual_highs :
    ((segLandTrace q79_upper 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (4, 12)) ∧
    ((segLandParseSegments q79_upper 0).items[1]?.map (fun s => (s.range.lo, s.range.hi)) = some (4, 12)) ∧
    ((segLandTrace q79_lower 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (2, 10)) ∧
    ((segLandParseSegments q79_lower 0).items[1]?.map (fun s => (s.range.lo, s.range.hi)) = some (2, 10)) ∧
    ((segLandTrace q79_lower_mod 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (2, 10)) ∧
    ((segLandTrace q79_upper_nt1 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (4, 12)) ∧
    ((segLandTrace q79_upper_nt2 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (8, 24)) ∧
    ((segLandParseSegments q79_upper_nt2 0).items[1]?.map (fun s => (s.range.lo, s.range.hi)) = some (8, 24))

theorem witness_A_tie6 :
    pA_tie6.length = 6 ∧
    penSummaryRat pA_tie6 = expectedSummaryRat .up (toRatList vA_tie6) ∧
    pA_tie6.IsChain links ∧
    projSegs (segLandTrace pA_tie6 0) = [(0, 3, some .noGap), (3, 6, none)] ∧
    runSegMin pA_tie6 0 = [(0, 3, some .noGap), (3, 6, none)] ∧
    runC1 pA_tie6 0 = [(0, 3, some .noGap), (3, 6, none)] ∧
    runD3 pA_tie6 0 = [(0, 5, none)]

theorem witness_A_gap8 :
    pA_gap8.length = 8 ∧
    penSummaryRat pA_gap8 = expectedSummaryRat .up (toRatList vA_gap8) ∧
    pA_gap8.IsChain links ∧
    projSegs (segLandTrace pA_gap8 0) = [(0, 7, none)] ∧
    runC1 pA_gap8 0 = [(0, 7, none)] ∧
    runSegMin pA_gap8 0 = [(0, 3, some .noGap), (3, 8, none)]

theorem witness_B_strict9 :
    pB_strict9.length = 9 ∧
    penSummaryRat pB_strict9 = expectedSummaryRat .up (toRatList vB_strict9) ∧
    pB_strict9.IsChain links ∧
    projSegs (segLandTrace pB_strict9 0) = [(0, 3, some .noGap), (3, 8, none)] ∧
    runSegLandStrict pB_strict9 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 9, none)] ∧
    runC1 pB_strict9 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 9, none)]

theorem witness_B_sweep11 :
    pB_sweep11.length = 11 ∧
    penSummaryRat pB_sweep11 = expectedSummaryRat .up (toRatList vB_sweep11) ∧
    pB_sweep11.IsChain links ∧
    projSegs (segLandTrace pB_sweep11 0) = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] ∧
    runSegLandSweep pB_sweep11 0 = [(0, 3, some .noGap), (3, 10, none)]

theorem witness_B_sweepBad15 :
    pB_sweepBad15.length = 15 ∧
    penSummaryRat pB_sweepBad15 = expectedSummaryRat .down (toRatList vB_sweepBad15) ∧
    pB_sweepBad15.IsChain links ∧
    runSegLandSweep pB_sweepBad15 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 15, none)] ∧
    ¬ RawSegValid pB_sweepBad15 (8, 15, none) ∧
    (∀ r ∈ runSegLand pB_sweepBad15 0, RawSegValid pB_sweepBad15 r)

theorem witness_C_onlyFScan8 :
    pC_fScan8.length = 8 ∧
    penSummaryRat pC_fScan8 = expectedSummaryRat .up (toRatList vC_fScan8) ∧
    pC_fScan8.IsChain links ∧
    projSegs (segLandTrace pC_fScan8 0) = [(0, 3, some .noGap), (3, 8, none)] ∧
    runC1 pC_fScan8 0 = [(0, 7, none)]

theorem witness_C_onlyFAbsorb13 :
    pC_fAbsorb13.length = 13 ∧
    penSummaryRat pC_fAbsorb13 = expectedSummaryRat .up (toRatList vC_fAbsorb13) ∧
    pC_fAbsorb13.IsChain links ∧
    projSegs (segLandTrace pC_fAbsorb13 0) = [(0, 3, some .noGap), (3, 12, none)] ∧
    runC1 pC_fAbsorb13 0 = [(0, 3, some .noGap), (3, 10, some .noGap), (10, 13, none)]

theorem witness_C_onlyCStrict9 :
    pC_cStrict9.length = 9 ∧
    penSummaryRat pC_cStrict9 = expectedSummaryRat .up (toRatList vC_cStrict9) ∧
    pC_cStrict9.IsChain links ∧
    projSegs (segLandTrace pC_cStrict9 0) = [(0, 3, some .noGap), (3, 8, none)] ∧
    runSegLandStrict pC_cStrict9 0 = [(0, 3, some .noGap), (3, 8, none)] ∧
    runC1 pC_cStrict9 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 9, none)]

theorem witness_C_onlyS9 :
    pC_sOrder9.length = 9 ∧
    penSummaryRat pC_sOrder9 = expectedSummaryRat .up (toRatList vC_sOrder9) ∧
    pC_sOrder9.IsChain links ∧
    projSegs (segLandTrace pC_sOrder9 0) = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] ∧
    runC1 pC_sOrder9 0 = [(0, 9, none)]

theorem witness_C_onlyT12 :
    pC_tTime12.length = 12 ∧
    penSummaryRat pC_tTime12 = expectedSummaryRat .down (toRatList vC_tTime12) ∧
    pC_tTime12.IsChain links ∧
    projSegs (segLandTrace pC_tTime12 0) = [(0, 7, some .noGap), (7, 12, none)] ∧
    runC1 pC_tTime12 0 = [(0, 3, some .noGap), (3, 12, none)]

theorem witness_C_multi11 :
    pC_multi11.length = 11 ∧
    penSummaryRat pC_multi11 = expectedSummaryRat .up (toRatList vC_multi11) ∧
    pC_multi11.IsChain links ∧
    projSegs (segLandTrace pC_multi11 0) = [(0, 3, some .noGap), (3, 10, none)] ∧
    runC1 pC_multi11 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]

```

### `drafts/Patched26.lean`（直接导入打补丁后主干 `Chan.Defs.Base.Segment`）

```lean
theorem patchedTable26 :
    allCases.length = 26 ∧
    (allCases.all fun (_, _, vs, expected) => cuts (pensOfRat (toRatList vs)) == expected) = true

theorem patchedLesson79Highs :
    ((segmentTrace .main (pensOfRat (toRatList v79_upper)) 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (4, 12)) ∧
    ((parseSegments .main (pensOfRat (toRatList v79_upper)) 0).items[1]?.map (fun s => (s.range.lo, s.range.hi)) = some (4, 12)) ∧
    ((segmentTrace .main (pensOfRat (toRatList v79_lower)) 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (2, 10)) ∧
    ((parseSegments .main (pensOfRat (toRatList v79_lower)) 0).items[1]?.map (fun s => (s.range.lo, s.range.hi)) = some (2, 10)) ∧
    ((segmentTrace .main (pensOfRat (toRatList v79_upper_nt1)) 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (4, 12)) ∧
    ((segmentTrace .main (pensOfRat (toRatList v79_upper_nt2)) 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (8, 24)) ∧
    ((parseSegments .main (pensOfRat (toRatList v79_upper_nt2)) 0).items[1]?.map (fun s => (s.range.lo, s.range.hi)) = some (8, 24))

```
