### `ChanExplore/D3Stable.lean`（公开定理 3 条）

```lean
-- ChanExplore/D3Stable.lean:399
theorem walkD3_stable (pos : Nat → Nat) {xs ys : List (Pen P)} (f g : Nat)
    (hp : xs <+: ys) (hf : f ≤ g)
    (chY : ys.IsChain links) (hgY : ∀ d, geometry d ys) :
    confirmedRows (walkD3 pos xs f) <+: confirmedRows (walkD3 pos ys g)

-- ChanExplore/D3Stable.lean:437
theorem d3_stable (pens : List (Pen P)) (k start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d, geometry d pens) :
    confirmedRows (traceD3 (pens.take k) start) <+: confirmedRows (traceD3 pens start)

-- ChanExplore/D3Stable.lean:445
theorem d3_stable_append (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d, geometry d (pens ++ extra)) :
    confirmedRows (traceD3 pens start) <+: confirmedRows (traceD3 (pens ++ extra) start)

```

### `ChanExplore/Step5Variants.lean`（公开定理 0 条）

（本模块仅含定义，无公开定理。）

### `ChanExplore/SegMin.lean`（公开定理 24 条）

```lean
-- ChanExplore/SegMin.lean:45
theorem traceSegMin_eq_v12a (pens : List (Pen P)) (start : Nat) :
    traceSegMin pens start = traceV12a pens start

-- ChanExplore/SegMin.lean:70
theorem tieIdx_spec (d : Dir) (tip L : P) (i : Nat) (xs : List (Pen P)) :
    (tieIdx d tip L i xs).map (fun _ => SegTermKind.noGap) = scanTieL d tip L xs

-- ChanExplore/SegMin.lean:78
theorem tieIdx_append (d : Dir) (tip L : P) (i k : Nat) (xs ys : List (Pen P))
    (h : tieIdx d tip L i xs = some k) :
    tieIdx d tip L i (xs ++ ys) = some k

-- ChanExplore/SegMin.lean:95
theorem tieIdx_lower (d : Dir) (tip L : P) (i k : Nat) (xs : List (Pen P))
    (h : tieIdx d tip L i xs = some k) : i ≤ k

-- ChanExplore/SegMin.lean:111
theorem tieIdx_last (d : Dir) (tip L : P) (i : Nat) (ys : List (Pen P)) (p : Pen P) (k : Nat)
    (hnone : tieIdx d tip L i ys = none)
    (hsome : tieIdx d tip L i (ys ++ [p]) = some k) :
    k = i + ys.length

-- ChanExplore/SegMin.lean:208
theorem observeTieL_noGap_eq_scanTieL (d : Dir) (f : Pen P) (xs : List (Pen P)) (i j : Nat)
    (hc : (f :: xs).IsChain links) (hg : geometry d (f :: xs)) (hr : f.dir ≠ d) :
    observeTieL d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs =
      scanTieL d f.start.pivot.extreme f.stop.pivot.extreme xs

-- ChanExplore/SegMin.lean:223
theorem observeTieL_kind (d : Dir) (kind : SegTermKind) (tip base : P) (i : Nat)
    (u v : List (FeatureElem P)) (ft st : Bool) (xs : List (Pen P)) (r : SegTermKind)
    (h : observeTieL d kind tip base i u v ft st xs = some r) : r = kind

-- ChanExplore/SegMin.lean:262
theorem markTieL_take_eq (d : Dir) (L : P) (i last k : Nat) (xs : List (Pen P)) :
    markTieL d L i last ((xs.take k).take k) = markTieL d L i last (xs.take k)

-- ChanExplore/SegMin.lean:266
theorem cutAtTieL_take_eq (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat) (c : Cut P)
    (h : cutAtTieL d f (xs.take k) k = some c) :
    cutAtTieL d f xs k = some c

-- ChanExplore/SegMin.lean:303
theorem cutAtTieL_bounds (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat) (c : Cut P)
    (h : cutAtTieL d f xs k = some c) :
    c.extra ≤ k ∧ c.extra ≤ xs.length ∧ c.head.start = f.start ∧ c.head.dir = f.dir

-- ChanExplore/SegMin.lean:388
theorem locate_tieL (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat)
    (hch : (f :: xs).IsChain links) (hf : f.dir ≠ d)
    (ht : tieIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs = some k) :
    ∃ (preL : List (Pen P)) (b' s' t' : Pen P) (tail : List (Pen P)) (c : Cut P),
      f :: xs = preL ++ b' :: s' :: t' :: tail ∧
      k = preL.length + 2 ∧
      preL.length % 2 = 0 ∧
      cutAtTieL d f xs k = some c ∧
      c.extra = preL.length ∧
      c.head.start = f.start ∧
      c.head.stop.pivot = b'.stop.pivot ∧
      c.apply xs = c.head :: s' :: t' :: tail ∧
      b'.dir ≠ d ∧ s'.dir = d ∧ t'.dir ≠ d ∧
      advances d.flip b'.stop.pivot.extreme t'.stop.pivot.extreme = true ∧
      advances d f.start.pivot.extreme s'.stop.pivot.extreme = false ∧
      advances d f.start.pivot.extreme t'.stop.pivot.extreme = false

-- ChanExplore/SegMin.lean:455
theorem cutAtTieL_apply_good (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat) (c : Cut P)
    (hch : (f :: xs).IsChain links) (hg : ∀ d', geometry d' (f :: xs)) (hf : f.dir ≠ d)
    (ht : tieIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs = some k)
    (hc : cutAtTieL d f xs k = some c) :
    (c.apply xs).IsChain links ∧ (∀ d', geometry d' (c.apply xs))

-- ChanExplore/SegMin.lean:564
theorem winnerTieL_none_of_short (i carry : Nat) (ps : List (Pen P))
    (hlen : ps.length ≤ 5) :
    winnerTieL i carry ps = none

-- ChanExplore/SegMin.lean:1038
theorem walkSegMin_fuel_indep (pos : Nat → Nat) (ps : List (Pen P)) (f1 f2 : Nat)
    (h1 : ps.length ≤ f1) (h2 : ps.length ≤ f2) :
    walkSegMin pos ps f1 = walkSegMin pos ps f2

-- ChanExplore/SegMin.lean:1072
theorem segMin_deterministic (pens : List (Pen P)) (start fuel : Nat)
    (hf : (pens.drop start).length ≤ fuel) :
    walkSegMin (start + ·) (pens.drop start) fuel = traceSegMin pens start

-- ChanExplore/SegMin.lean:1265
theorem segMin_wellformed (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    let rs

-- ChanExplore/SegMin.lean:1768
theorem segMin_rawValidAll (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    RawValidAll pens (runSegMin pens start)

-- ChanExplore/SegMin.lean:1782
theorem segMin_rawValid (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    RawValid pens (runSegMin pens start)

-- ChanExplore/SegMin.lean:1788
theorem v12aSweep_rawValidAll (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    RawValidAll pens (runV12aSweep pens start)

-- ChanExplore/SegMin.lean:1958
theorem segMin_stable (pens : List (Pen P)) (k start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) :
    confirmedRows (traceSegMin (pens.take k) start) <+: confirmedRows (traceSegMin pens start)

-- ChanExplore/SegMin.lean:1974
theorem segMin_stable_append (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d', geometry d' (pens ++ extra)) :
    confirmedRows (traceSegMin pens start) <+: confirmedRows (traceSegMin (pens ++ extra) start)

-- ChanExplore/SegMin.lean:1981
theorem segMin_stable_endpoints (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d', geometry d' (pens ++ extra)) :
    projRows (confirmedRows (traceSegMin pens start)) <+:
      projRows (confirmedRows (traceSegMin (pens ++ extra) start))

-- ChanExplore/SegMin.lean:1988
theorem v12aSweep_stable (pens : List (Pen P)) (k start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) :
    confirmedRows (traceV12aSweep (pens.take k) start) <+: confirmedRows (traceV12aSweep pens start)

-- ChanExplore/SegMin.lean:2003
theorem v12aSweep_stable_append (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d', geometry d' (pens ++ extra)) :
    confirmedRows (traceV12aSweep pens start) <+: confirmedRows (traceV12aSweep (pens ++ extra) start)

```

### `ChanExplore/SegMinMain.lean`（公开定理 7 条）

```lean
-- ChanExplore/SegMinMain.lean:57
theorem rawSegmentOfRow_of_valid (pens : List (Pen P)) (r : Row P)
    (hv : RawSegValid pens (rowProj r)) :
    ∃ s : Segment P,
      rawSegmentOfRow pens r = some s ∧
      s.firstPen = r.seg.firstPen ∧
      s.firstPen + 3 + s.more.length = r.endVertex ∧
      s.endedBy = r.seg.endedBy ∧
      s.a :: s.b :: s.c :: s.more = rawSlice pens r.seg.firstPen r.endVertex ∧
      s.penSpan.first = r.seg.firstPen ∧
      s.penSpan.last + 1 = r.endVertex

-- ChanExplore/SegMinMain.lean:105
theorem segMinTrace_proj_eq (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length) :
    projSegs (segMinTrace pens start) = runSegMin pens start

-- ChanExplore/SegMinMain.lean:112
theorem segMinTrace_length_eq (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length) :
    (segMinTrace pens start).length = (traceSegMin pens start).length

-- ChanExplore/SegMinMain.lean:122
theorem segMinTrace_segment_fields (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length) :
    ∀ s ∈ segMinTrace pens start,
      let slice

-- ChanExplore/SegMinMain.lean:153
theorem segMinTrace_toSeg_extrema (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length) :
    ∀ s ∈ segMinTrace pens start,
      let slice

-- ChanExplore/SegMinMain.lean:172
theorem segMinTrace_wellformed (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length) :
    let ss

-- ChanExplore/SegMinMain.lean:334
theorem segMinTrace_confirmed_stable (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d', geometry d' (pens ++ extra))
    (hs : start ≤ pens.length) :
    ((segMinTrace pens start).filter fun s => s.endedBy.isSome) <+:
      ((segMinTrace (pens ++ extra) start).filter fun s => s.endedBy.isSome)

```

### `ChanExplore/SegMinAgree.lean`（公开定理 10 条）

```lean
-- ChanExplore/SegMinAgree.lean:45
theorem noFirstIncScan_prefix (d : Dir) (tip base : P) (xs ys : List (Pen P))
    (h : NoFirstIncScan d tip base (xs ++ ys)) :
    NoFirstIncScan d tip base xs

-- ChanExplore/SegMinAgree.lean:60
theorem scanTieL_eq_scanMain_of_noFirstInc (d : Dir) (tip base : P) (xs : List (Pen P))
    (h : NoFirstIncScan d tip base xs) :
    scanTieL d tip base xs = scanMain d tip base xs

-- ChanExplore/SegMinAgree.lean:115
theorem noSecondConflict_prefix (d : Dir) (tip base : P) (i : Nat)
    (u v : List (FeatureElem P)) (ft st : Bool) (xs ys : List (Pen P))
    (h : NoSecondConflict d tip base i u v ft st (xs ++ ys)) :
    NoSecondConflict d tip base i u v ft st xs

-- ChanExplore/SegMinAgree.lean:146
theorem observeTieL_second_eq_observeBreak (d : Dir) (tip base : P) (i : Nat)
    (u v : List (FeatureElem P)) (ft st : Bool) (xs : List (Pen P))
    (h : NoSecondConflict d tip base i u v ft st xs) :
    observeTieL d .secondFractal tip base i u v ft st xs =
      observeBreak d .secondFractal tip base i u v ft st xs

-- ChanExplore/SegMinAgree.lean:198
theorem candNoBreakDiff_prefix (d : Dir) (before after1 after2 : List (Pen P))
    (h : CandNoBreakDiff d before (after1 ++ after2)) :
    CandNoBreakDiff d before after1

-- ChanExplore/SegMinAgree.lean:228
theorem breakTieL_eq_segmentBreak_main (d : Dir) (before after : List (Pen P))
    (hch : after.IsChain links) (hg : geometry d after)
    (hnd : CandNoBreakDiff d before after) :
    breakTieL d before after = segmentBreak .main d before after

-- ChanExplore/SegMinAgree.lean:770
theorem agreePath_of_global (pens : List (Pen P)) (h : GlobalAgree pens) :
    ∀ j fuel, j ≤ pens.length → AgreePath (pens.drop j) fuel

-- ChanExplore/SegMinAgree.lean:894
theorem segMinTrace_eq_main_of_agreePath (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length)
    (hap : AgreePath (pens.drop start) (pens.drop start).length) :
    segMinTrace pens start = segmentTrace .main pens start

-- ChanExplore/SegMinAgree.lean:902
theorem segMinTrace_eq_main_of_globalAgree (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length)
    (hga : GlobalAgree pens) :
    segMinTrace pens start = segmentTrace .main pens start

-- ChanExplore/SegMinAgree.lean:909
theorem runSegMin_eq_main_of_agreePath (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length)
    (hap : AgreePath (pens.drop start) (pens.drop start).length) :
    runSegMin pens start = runC1 pens start

```

### `ChanTest/Step5Table26.lean`（公开定理 42 条）

```lean
-- ChanTest/Step5Table26.lean:25
theorem d3_26_eq_c7 :
    runD3 q79_upper 0 = runC7 q79_upper 0 ∧
    runD3 q79_lower 0 = runC7 q79_lower 0 ∧
    runD3 q79_lower_mod 0 = runC7 q79_lower_mod 0 ∧
    runD3 q79_upper_nt1 0 = runC7 q79_upper_nt1 0 ∧
    runD3 q79_upper_nt2 0 = runC7 q79_upper_nt2 0 ∧
    runD3 q81_1a 0 = runC7 q81_1a 0 ∧ runD3 q81_1b 0 = runC7 q81_1b 0 ∧ runD3 q81_1c 0 = runC7 q81_1c 0 ∧
    runD3 q81_1d 0 = runC7 q81_1d 0 ∧ runD3 q81_1e 0 = runC7 q81_1e 0 ∧ runD3 q81_1f 0 = runC7 q81_1f 0 ∧
    runD3 q81_1g 0 = runC7 q81_1g 0 ∧ runD3 q81_1h 0 = runC7 q81_1h 0 ∧ runD3 q81_1i 0 = runC7 q81_1i 0 ∧
    runD3 q81_2a 0 = runC7 q81_2a 0 ∧ runD3 q81_2b 0 = runC7 q81_2b 0 ∧ runD3 q81_2c 0 = runC7 q81_2c 0 ∧
    runD3 q81_2d 0 = runC7 q81_2d 0 ∧ runD3 q81_2e 0 = runC7 q81_2e 0 ∧ runD3 q81_2f 0 = runC7 q81_2f 0 ∧
    runD3 q81_2g 0 = runC7 q81_2g 0 ∧ runD3 q81_2h 0 = runC7 q81_2h 0 ∧ runD3 q81_2i 0 = runC7 q81_2i 0 ∧
    runD3 q78_52 0 = runC7 q78_52 0 ∧ runD3 q67_28_up 0 = runC7 q67_28_up 0 ∧
    runD3 q67_28_down 0 = runC7 q67_28_down 0

-- ChanTest/Step5Table26.lean:41
theorem segMin_79_upper     : runSegMin q79_upper     0 = runD3 q79_upper     0

-- ChanTest/Step5Table26.lean:42
theorem segMin_79_lower     : runSegMin q79_lower     0 = runD3 q79_lower     0

-- ChanTest/Step5Table26.lean:43
theorem segMin_79_lower_mod : runSegMin q79_lower_mod 0 = runD3 q79_lower_mod 0

-- ChanTest/Step5Table26.lean:44
theorem segMin_79_upper_nt1 : runSegMin q79_upper_nt1 0 = runD3 q79_upper_nt1 0

-- ChanTest/Step5Table26.lean:45
theorem segMin_79_upper_nt2 : runSegMin q79_upper_nt2 0 = runD3 q79_upper_nt2 0

-- ChanTest/Step5Table26.lean:46
theorem segMin_81_1a : runSegMin q81_1a 0 = runD3 q81_1a 0

-- ChanTest/Step5Table26.lean:47
theorem segMin_81_1b : runSegMin q81_1b 0 = runD3 q81_1b 0

-- ChanTest/Step5Table26.lean:48
theorem segMin_81_1c : runSegMin q81_1c 0 = runD3 q81_1c 0

-- ChanTest/Step5Table26.lean:49
theorem segMin_81_1d : runSegMin q81_1d 0 = runD3 q81_1d 0

-- ChanTest/Step5Table26.lean:50
theorem segMin_81_1e : runSegMin q81_1e 0 = runD3 q81_1e 0

-- ChanTest/Step5Table26.lean:51
theorem segMin_81_1f : runSegMin q81_1f 0 = runD3 q81_1f 0

-- ChanTest/Step5Table26.lean:52
theorem segMin_81_1g : runSegMin q81_1g 0 = runD3 q81_1g 0

-- ChanTest/Step5Table26.lean:53
theorem segMin_81_1h : runSegMin q81_1h 0 = runD3 q81_1h 0

-- ChanTest/Step5Table26.lean:54
theorem segMin_81_1i : runSegMin q81_1i 0 = runD3 q81_1i 0

-- ChanTest/Step5Table26.lean:55
theorem segMin_81_2a : runSegMin q81_2a 0 = runD3 q81_2a 0

-- ChanTest/Step5Table26.lean:56
theorem segMin_81_2b : runSegMin q81_2b 0 = runD3 q81_2b 0

-- ChanTest/Step5Table26.lean:57
theorem segMin_81_2c : runSegMin q81_2c 0 = runD3 q81_2c 0

-- ChanTest/Step5Table26.lean:58
theorem segMin_81_2d : runSegMin q81_2d 0 = runD3 q81_2d 0

-- ChanTest/Step5Table26.lean:59
theorem segMin_81_2e : runSegMin q81_2e 0 = runD3 q81_2e 0

-- ChanTest/Step5Table26.lean:60
theorem segMin_81_2f : runSegMin q81_2f 0 = runD3 q81_2f 0

-- ChanTest/Step5Table26.lean:61
theorem segMin_81_2g : runSegMin q81_2g 0 = runD3 q81_2g 0

-- ChanTest/Step5Table26.lean:62
theorem segMin_81_2h : runSegMin q81_2h 0 = runD3 q81_2h 0

-- ChanTest/Step5Table26.lean:63
theorem segMin_81_2i : runSegMin q81_2i 0 = runD3 q81_2i 0

-- ChanTest/Step5Table26.lean:64
theorem segMin_78_52      : runSegMin q78_52      0 = runD3 q78_52      0

-- ChanTest/Step5Table26.lean:65
theorem segMin_67_28_up   : runSegMin q67_28_up   0 = runD3 q67_28_up   0

-- ChanTest/Step5Table26.lean:66
theorem segMin_67_28_down : runSegMin q67_28_down 0 = runD3 q67_28_down 0

-- ChanTest/Step5Table26.lean:68
theorem score_r2_segMin :
    scoreR2_drawn4 (runSegMin · 0) = 4 ∧
    scoreR2_textMod5 (runSegMin · 0) = 5 ∧
    scoreR2_rest17 (runSegMin · 0) = 17 ∧
    scoreAll26GradeAB (runSegMin · 0) = 26

-- ChanTest/Step5Table26.lean:75
theorem v12b_26_eq_d3 :
    runV12b q79_upper 0 = runD3 q79_upper 0 ∧
    runV12b q79_lower 0 = runD3 q79_lower 0 ∧
    runV12b q79_lower_mod 0 = runD3 q79_lower_mod 0 ∧
    runV12b q79_upper_nt1 0 = runD3 q79_upper_nt1 0 ∧
    runV12b q79_upper_nt2 0 = runD3 q79_upper_nt2 0 ∧
    runV12b q81_1a 0 = runD3 q81_1a 0 ∧ runV12b q81_1b 0 = runD3 q81_1b 0 ∧ runV12b q81_1c 0 = runD3 q81_1c 0 ∧
    runV12b q81_1d 0 = runD3 q81_1d 0 ∧ runV12b q81_1e 0 = runD3 q81_1e 0 ∧ runV12b q81_1f 0 = runD3 q81_1f 0 ∧
    runV12b q81_1g 0 = runD3 q81_1g 0 ∧ runV12b q81_1h 0 = runD3 q81_1h 0 ∧ runV12b q81_1i 0 = runD3 q81_1i 0 ∧
    runV12b q81_2a 0 = runD3 q81_2a 0 ∧ runV12b q81_2b 0 = runD3 q81_2b 0 ∧ runV12b q81_2c 0 = runD3 q81_2c 0 ∧
    runV12b q81_2d 0 = runD3 q81_2d 0 ∧ runV12b q81_2e 0 = runD3 q81_2e 0 ∧ runV12b q81_2f 0 = runD3 q81_2f 0 ∧
    runV12b q81_2g 0 = runD3 q81_2g 0 ∧ runV12b q81_2h 0 = runD3 q81_2h 0 ∧ runV12b q81_2i 0 = runD3 q81_2i 0 ∧
    runV12b q78_52 0 = runD3 q78_52 0 ∧ runV12b q67_28_up 0 = runD3 q67_28_up 0 ∧
    runV12b q67_28_down 0 = runD3 q67_28_down 0

-- ChanTest/Step5Table26.lean:90
theorem score_r2_v12b :
    scoreR2_drawn4 (runV12b · 0) = 4 ∧
    scoreR2_textMod5 (runV12b · 0) = 5 ∧
    scoreR2_rest17 (runV12b · 0) = 17 ∧
    scoreAll26GradeAB (runV12b · 0) = 26

-- ChanTest/Step5Table26.lean:97
theorem v17_26_eq_d3 :
    runV17 q79_upper 0 = runD3 q79_upper 0 ∧
    runV17 q79_lower 0 = runD3 q79_lower 0 ∧
    runV17 q79_lower_mod 0 = runD3 q79_lower_mod 0 ∧
    runV17 q79_upper_nt1 0 = runD3 q79_upper_nt1 0 ∧
    runV17 q79_upper_nt2 0 = runD3 q79_upper_nt2 0 ∧
    runV17 q81_1a 0 = runD3 q81_1a 0 ∧ runV17 q81_1b 0 = runD3 q81_1b 0 ∧ runV17 q81_1c 0 = runD3 q81_1c 0 ∧
    runV17 q81_1d 0 = runD3 q81_1d 0 ∧ runV17 q81_1e 0 = runD3 q81_1e 0 ∧ runV17 q81_1f 0 = runD3 q81_1f 0 ∧
    runV17 q81_1g 0 = runD3 q81_1g 0 ∧ runV17 q81_1h 0 = runD3 q81_1h 0 ∧ runV17 q81_1i 0 = runD3 q81_1i 0 ∧
    runV17 q81_2a 0 = runD3 q81_2a 0 ∧ runV17 q81_2b 0 = runD3 q81_2b 0 ∧ runV17 q81_2c 0 = runD3 q81_2c 0 ∧
    runV17 q81_2d 0 = runD3 q81_2d 0 ∧ runV17 q81_2e 0 = runD3 q81_2e 0 ∧ runV17 q81_2f 0 = runD3 q81_2f 0 ∧
    runV17 q81_2g 0 = runD3 q81_2g 0 ∧ runV17 q81_2h 0 = runD3 q81_2h 0 ∧ runV17 q81_2i 0 = runD3 q81_2i 0 ∧
    runV17 q78_52 0 = runD3 q78_52 0 ∧ runV17 q67_28_up 0 = runD3 q67_28_up 0 ∧
    runV17 q67_28_down 0 = runD3 q67_28_down 0

-- ChanTest/Step5Table26.lean:112
theorem score_r2_v17 :
    scoreR2_drawn4 (runV17 · 0) = 4 ∧
    scoreR2_textMod5 (runV17 · 0) = 5 ∧
    scoreR2_rest17 (runV17 · 0) = 17 ∧
    scoreAll26GradeAB (runV17 · 0) = 26

-- ChanTest/Step5Table26.lean:119
theorem v2_diffs_and_eq :
    runV2 q79_upper 0 = [(0, 11, none)] ∧
    runV2 q79_lower 0 = [(0, 11, none)] ∧
    runV2 q79_lower_mod 0 = [(0, 11, none)] ∧
    runV2 q79_upper_nt1 0 = [(0, 11, none)] ∧
    runV2 q79_upper_nt2 0 = [(0, 11, none)] ∧
    runV2 q81_1a 0 = runD3 q81_1a 0 ∧ runV2 q81_1b 0 = runD3 q81_1b 0 ∧ runV2 q81_1c 0 = runD3 q81_1c 0 ∧
    runV2 q81_1d 0 = runD3 q81_1d 0 ∧ runV2 q81_1e 0 = runD3 q81_1e 0 ∧ runV2 q81_1f 0 = runD3 q81_1f 0 ∧
    runV2 q81_1g 0 = runD3 q81_1g 0 ∧ runV2 q81_1h 0 = runD3 q81_1h 0 ∧ runV2 q81_1i 0 = runD3 q81_1i 0 ∧
    runV2 q81_2a 0 = runD3 q81_2a 0 ∧ runV2 q81_2b 0 = runD3 q81_2b 0 ∧ runV2 q81_2c 0 = runD3 q81_2c 0 ∧
    runV2 q81_2d 0 = runD3 q81_2d 0 ∧ runV2 q81_2e 0 = runD3 q81_2e 0 ∧ runV2 q81_2f 0 = runD3 q81_2f 0 ∧
    runV2 q81_2g 0 = runD3 q81_2g 0 ∧ runV2 q81_2h 0 = runD3 q81_2h 0 ∧ runV2 q81_2i 0 = runD3 q81_2i 0 ∧
    runV2 q78_52 0 = runD3 q78_52 0 ∧ runV2 q67_28_up 0 = runD3 q67_28_up 0 ∧
    runV2 q67_28_down 0 = runD3 q67_28_down 0

-- ChanTest/Step5Table26.lean:134
theorem score_r2_v2 :
    scoreR2_drawn4 (runV2 · 0) = 2 ∧
    scoreR2_textMod5 (runV2 · 0) = 4 ∧
    scoreR2_rest17 (runV2 · 0) = 15 ∧
    scoreAll26GradeAB (runV2 · 0) = 21

-- ChanTest/Step5Table26.lean:141
theorem v4_diffs_and_eq :
    runV4 q81_1g 0 = [(0, 9, none)] ∧
    runV4 q81_2g 0 = [(0, 9, none)] ∧
    runV4 q79_upper 0 = runD3 q79_upper 0 ∧
    runV4 q79_lower 0 = runD3 q79_lower 0 ∧
    runV4 q79_lower_mod 0 = runD3 q79_lower_mod 0 ∧
    runV4 q79_upper_nt1 0 = runD3 q79_upper_nt1 0 ∧
    runV4 q79_upper_nt2 0 = runD3 q79_upper_nt2 0 ∧
    runV4 q81_1a 0 = runD3 q81_1a 0 ∧ runV4 q81_1b 0 = runD3 q81_1b 0 ∧ runV4 q81_1c 0 = runD3 q81_1c 0 ∧
    runV4 q81_1d 0 = runD3 q81_1d 0 ∧ runV4 q81_1e 0 = runD3 q81_1e 0 ∧ runV4 q81_1f 0 = runD3 q81_1f 0 ∧
    runV4 q81_1h 0 = runD3 q81_1h 0 ∧ runV4 q81_1i 0 = runD3 q81_1i 0 ∧
    runV4 q81_2a 0 = runD3 q81_2a 0 ∧ runV4 q81_2b 0 = runD3 q81_2b 0 ∧ runV4 q81_2c 0 = runD3 q81_2c 0 ∧
    runV4 q81_2d 0 = runD3 q81_2d 0 ∧ runV4 q81_2e 0 = runD3 q81_2e 0 ∧ runV4 q81_2f 0 = runD3 q81_2f 0 ∧
    runV4 q81_2h 0 = runD3 q81_2h 0 ∧ runV4 q81_2i 0 = runD3 q81_2i 0 ∧
    runV4 q78_52 0 = runD3 q78_52 0 ∧ runV4 q67_28_up 0 = runD3 q67_28_up 0 ∧
    runV4 q67_28_down 0 = runD3 q67_28_down 0

-- ChanTest/Step5Table26.lean:158
theorem score_r2_v4 :
    scoreR2_drawn4 (runV4 · 0) = 4 ∧
    scoreR2_textMod5 (runV4 · 0) = 3 ∧
    scoreR2_rest17 (runV4 · 0) = 17 ∧
    scoreAll26GradeAB (runV4 · 0) = 24

-- ChanTest/Step5Table26.lean:165
theorem v10_diffs_and_eq :
    runV10 q79_upper 0 = [(0, 3, some .noGap), (3, 10, none)] ∧
    runV10 q79_lower_mod 0 = [(0, 3, some .noGap), (3, 10, none)] ∧
    runV10 q79_upper_nt1 0 = [(0, 3, some .noGap), (3, 10, none)] ∧
    runV10 q79_upper_nt2 0 = [(0, 3, some .noGap), (3, 10, none)] ∧
    runV10 q79_lower 0 = runD3 q79_lower 0 ∧
    runV10 q81_1a 0 = runD3 q81_1a 0 ∧ runV10 q81_1b 0 = runD3 q81_1b 0 ∧ runV10 q81_1c 0 = runD3 q81_1c 0 ∧
    runV10 q81_1d 0 = runD3 q81_1d 0 ∧ runV10 q81_1e 0 = runD3 q81_1e 0 ∧ runV10 q81_1f 0 = runD3 q81_1f 0 ∧
    runV10 q81_1g 0 = runD3 q81_1g 0 ∧ runV10 q81_1h 0 = runD3 q81_1h 0 ∧ runV10 q81_1i 0 = runD3 q81_1i 0 ∧
    runV10 q81_2a 0 = runD3 q81_2a 0 ∧ runV10 q81_2b 0 = runD3 q81_2b 0 ∧ runV10 q81_2c 0 = runD3 q81_2c 0 ∧
    runV10 q81_2d 0 = runD3 q81_2d 0 ∧ runV10 q81_2e 0 = runD3 q81_2e 0 ∧ runV10 q81_2f 0 = runD3 q81_2f 0 ∧
    runV10 q81_2g 0 = runD3 q81_2g 0 ∧ runV10 q81_2h 0 = runD3 q81_2h 0 ∧ runV10 q81_2i 0 = runD3 q81_2i 0 ∧
    runV10 q78_52 0 = runD3 q78_52 0 ∧ runV10 q67_28_up 0 = runD3 q67_28_up 0 ∧
    runV10 q67_28_down 0 = runD3 q67_28_down 0

-- ChanTest/Step5Table26.lean:180
theorem score_r2_v10 :
    scoreR2_drawn4 (runV10 · 0) = 3 ∧
    scoreR2_textMod5 (runV10 · 0) = 4 ∧
    scoreR2_rest17 (runV10 · 0) = 15 ∧
    scoreAll26GradeAB (runV10 · 0) = 22

-- ChanTest/Step5Table26.lean:187
theorem v13_diffs_and_eq :
    runV13 q79_lower 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] ∧
    runV13 q79_upper 0 = runD3 q79_upper 0 ∧
    runV13 q79_lower_mod 0 = runD3 q79_lower_mod 0 ∧
    runV13 q79_upper_nt1 0 = runD3 q79_upper_nt1 0 ∧
    runV13 q79_upper_nt2 0 = runD3 q79_upper_nt2 0 ∧
    runV13 q81_1a 0 = runD3 q81_1a 0 ∧ runV13 q81_1b 0 = runD3 q81_1b 0 ∧ runV13 q81_1c 0 = runD3 q81_1c 0 ∧
    runV13 q81_1d 0 = runD3 q81_1d 0 ∧ runV13 q81_1e 0 = runD3 q81_1e 0 ∧ runV13 q81_1f 0 = runD3 q81_1f 0 ∧
    runV13 q81_1g 0 = runD3 q81_1g 0 ∧ runV13 q81_1h 0 = runD3 q81_1h 0 ∧ runV13 q81_1i 0 = runD3 q81_1i 0 ∧
    runV13 q81_2a 0 = runD3 q81_2a 0 ∧ runV13 q81_2b 0 = runD3 q81_2b 0 ∧ runV13 q81_2c 0 = runD3 q81_2c 0 ∧
    runV13 q81_2d 0 = runD3 q81_2d 0 ∧ runV13 q81_2e 0 = runD3 q81_2e 0 ∧ runV13 q81_2f 0 = runD3 q81_2f 0 ∧
    runV13 q81_2g 0 = runD3 q81_2g 0 ∧ runV13 q81_2h 0 = runD3 q81_2h 0 ∧ runV13 q81_2i 0 = runD3 q81_2i 0 ∧
    runV13 q78_52 0 = runD3 q78_52 0 ∧ runV13 q67_28_up 0 = runD3 q67_28_up 0 ∧
    runV13 q67_28_down 0 = runD3 q67_28_down 0

-- ChanTest/Step5Table26.lean:202
theorem score_r2_v13 :
    scoreR2_drawn4 (runV13 · 0) = 3 ∧
    scoreR2_textMod5 (runV13 · 0) = 5 ∧
    scoreR2_rest17 (runV13 · 0) = 17 ∧
    scoreAll26GradeAB (runV13 · 0) = 25

-- ChanTest/Step5Table26.lean:209
theorem v12aSweep_26_eq_d3 :
    runV12aSweep q79_upper 0 = runD3 q79_upper 0 ∧
    runV12aSweep q79_lower 0 = runD3 q79_lower 0 ∧
    runV12aSweep q79_lower_mod 0 = runD3 q79_lower_mod 0 ∧
    runV12aSweep q79_upper_nt1 0 = runD3 q79_upper_nt1 0 ∧
    runV12aSweep q79_upper_nt2 0 = runD3 q79_upper_nt2 0 ∧
    runV12aSweep q81_1a 0 = runD3 q81_1a 0 ∧ runV12aSweep q81_1b 0 = runD3 q81_1b 0 ∧ runV12aSweep q81_1c 0 = runD3 q81_1c 0 ∧
    runV12aSweep q81_1d 0 = runD3 q81_1d 0 ∧ runV12aSweep q81_1e 0 = runD3 q81_1e 0 ∧ runV12aSweep q81_1f 0 = runD3 q81_1f 0 ∧
    runV12aSweep q81_1g 0 = runD3 q81_1g 0 ∧ runV12aSweep q81_1h 0 = runD3 q81_1h 0 ∧ runV12aSweep q81_1i 0 = runD3 q81_1i 0 ∧
    runV12aSweep q81_2a 0 = runD3 q81_2a 0 ∧ runV12aSweep q81_2b 0 = runD3 q81_2b 0 ∧ runV12aSweep q81_2c 0 = runD3 q81_2c 0 ∧
    runV12aSweep q81_2d 0 = runD3 q81_2d 0 ∧ runV12aSweep q81_2e 0 = runD3 q81_2e 0 ∧ runV12aSweep q81_2f 0 = runD3 q81_2f 0 ∧
    runV12aSweep q81_2g 0 = runD3 q81_2g 0 ∧ runV12aSweep q81_2h 0 = runD3 q81_2h 0 ∧ runV12aSweep q81_2i 0 = runD3 q81_2i 0 ∧
    runV12aSweep q78_52 0 = runD3 q78_52 0 ∧ runV12aSweep q67_28_up 0 = runD3 q67_28_up 0 ∧
    runV12aSweep q67_28_down 0 = runD3 q67_28_down 0

-- ChanTest/Step5Table26.lean:224
theorem v14Strict_26_eq_d3 :
    runV14Strict q79_upper 0 = runD3 q79_upper 0 ∧
    runV14Strict q79_lower 0 = runD3 q79_lower 0 ∧
    runV14Strict q79_lower_mod 0 = runD3 q79_lower_mod 0 ∧
    runV14Strict q79_upper_nt1 0 = runD3 q79_upper_nt1 0 ∧
    runV14Strict q79_upper_nt2 0 = runD3 q79_upper_nt2 0 ∧
    runV14Strict q81_1a 0 = runD3 q81_1a 0 ∧ runV14Strict q81_1b 0 = runD3 q81_1b 0 ∧ runV14Strict q81_1c 0 = runD3 q81_1c 0 ∧
    runV14Strict q81_1d 0 = runD3 q81_1d 0 ∧ runV14Strict q81_1e 0 = runD3 q81_1e 0 ∧ runV14Strict q81_1f 0 = runD3 q81_1f 0 ∧
    runV14Strict q81_1g 0 = runD3 q81_1g 0 ∧ runV14Strict q81_1h 0 = runD3 q81_1h 0 ∧ runV14Strict q81_1i 0 = runD3 q81_1i 0 ∧
    runV14Strict q81_2a 0 = runD3 q81_2a 0 ∧ runV14Strict q81_2b 0 = runD3 q81_2b 0 ∧ runV14Strict q81_2c 0 = runD3 q81_2c 0 ∧
    runV14Strict q81_2d 0 = runD3 q81_2d 0 ∧ runV14Strict q81_2e 0 = runD3 q81_2e 0 ∧ runV14Strict q81_2f 0 = runD3 q81_2f 0 ∧
    runV14Strict q81_2g 0 = runD3 q81_2g 0 ∧ runV14Strict q81_2h 0 = runD3 q81_2h 0 ∧ runV14Strict q81_2i 0 = runD3 q81_2i 0 ∧
    runV14Strict q78_52 0 = runD3 q78_52 0 ∧ runV14Strict q67_28_up 0 = runD3 q67_28_up 0 ∧
    runV14Strict q67_28_down 0 = runD3 q67_28_down 0

```

### `ChanTest/Step5MainCheck.lean`（公开定理 4 条）

```lean
-- ChanTest/Step5MainCheck.lean:39
theorem segMinTrace_lesson79_four_highs :
    ((segMinTrace q79_upper 0)[1]?.map segCheckOf = some ⟨3, 2, 3, 7, some .noGap, 4, 12⟩) ∧
    ((segMinTrace q79_lower_mod 0)[1]?.map segCheckOf = some ⟨3, 2, 3, 7, some .noGap, 2, 10⟩) ∧
    ((segMinTrace q79_upper_nt1 0)[1]?.map segCheckOf = some ⟨3, 2, 3, 7, some .noGap, 4, 12⟩) ∧
    ((segMinTrace q79_upper_nt2 0)[1]?.map segCheckOf = some ⟨3, 2, 3, 7, some .noGap, 8, 24⟩)

-- ChanTest/Step5MainCheck.lean:47
theorem segMinParseSegments_lesson79_four_highs :
    ((segMinParseSegments q79_upper 0).items[1]?.map (fun s => (s.dir, s.range.lo, s.range.hi)) = some (.up, 4, 12)) ∧
    ((segMinParseSegments q79_lower_mod 0).items[1]?.map (fun s => (s.dir, s.range.lo, s.range.hi)) = some (.up, 2, 10)) ∧
    ((segMinParseSegments q79_upper_nt1 0).items[1]?.map (fun s => (s.dir, s.range.lo, s.range.hi)) = some (.up, 4, 12)) ∧
    ((segMinParseSegments q79_upper_nt2 0).items[1]?.map (fun s => (s.dir, s.range.lo, s.range.hi)) = some (.up, 8, 24))

-- ChanTest/Step5MainCheck.lean:55
theorem segMinTrace_26_eq_runSegMin :
    projSegs (segMinTrace q79_upper 0) = runSegMin q79_upper 0 ∧
    projSegs (segMinTrace q79_lower 0) = runSegMin q79_lower 0 ∧
    projSegs (segMinTrace q79_lower_mod 0) = runSegMin q79_lower_mod 0 ∧
    projSegs (segMinTrace q79_upper_nt1 0) = runSegMin q79_upper_nt1 0 ∧
    projSegs (segMinTrace q79_upper_nt2 0) = runSegMin q79_upper_nt2 0 ∧
    projSegs (segMinTrace q81_1a 0) = runSegMin q81_1a 0 ∧
    projSegs (segMinTrace q81_1b 0) = runSegMin q81_1b 0 ∧
    projSegs (segMinTrace q81_1c 0) = runSegMin q81_1c 0 ∧
    projSegs (segMinTrace q81_1d 0) = runSegMin q81_1d 0 ∧
    projSegs (segMinTrace q81_1e 0) = runSegMin q81_1e 0 ∧
    projSegs (segMinTrace q81_1f 0) = runSegMin q81_1f 0 ∧
    projSegs (segMinTrace q81_1g 0) = runSegMin q81_1g 0 ∧
    projSegs (segMinTrace q81_1h 0) = runSegMin q81_1h 0 ∧
    projSegs (segMinTrace q81_1i 0) = runSegMin q81_1i 0 ∧
    projSegs (segMinTrace q81_2a 0) = runSegMin q81_2a 0 ∧
    projSegs (segMinTrace q81_2b 0) = runSegMin q81_2b 0 ∧
    projSegs (segMinTrace q81_2c 0) = runSegMin q81_2c 0 ∧
    projSegs (segMinTrace q81_2d 0) = runSegMin q81_2d 0 ∧
    projSegs (segMinTrace q81_2e 0) = runSegMin q81_2e 0 ∧
    projSegs (segMinTrace q81_2f 0) = runSegMin q81_2f 0 ∧
    projSegs (segMinTrace q81_2g 0) = runSegMin q81_2g 0 ∧
    projSegs (segMinTrace q81_2h 0) = runSegMin q81_2h 0 ∧
    projSegs (segMinTrace q81_2i 0) = runSegMin q81_2i 0 ∧
    projSegs (segMinTrace q78_52 0) = runSegMin q78_52 0 ∧
    projSegs (segMinTrace q67_28_up 0) = runSegMin q67_28_up 0 ∧
    projSegs (segMinTrace q67_28_down 0) = runSegMin q67_28_down 0

-- ChanTest/Step5MainCheck.lean:85
theorem segMinTrace_ps16_check :
    projSegs (segMinTrace ps16 0) = runSegMin ps16 0 ∧
    runSegMin ps16 0 = [(0, 3, some .noGap), (3, 8, some .secondFractal), (8, 13, some .noGap), (13, 16, none)]

```

### `ChanTest/Step5CompareA.lean`（公开定理 16 条）

```lean
-- ChanTest/Step5CompareA.lean:35
theorem item1_8_9_entry_gate_none (d : Dir) (before after : List (Pen P)) :
    ((stdFeatureSeq d (featureSeq d before)).getLast? = none →
      breakPure81 d before after = none ∧ breakTieL d before after = none ∧
      segmentBreak .main d before after = none) ∧
    (after.length < 3 →
      breakPure81 d before after = none ∧ breakTieL d before after = none ∧
      segmentBreak .main d before after = none)

-- ChanTest/Step5CompareA.lean:58
theorem item15_second_no_rewrite (f : Pen P) (k : Nat) (xs : List (Pen P)) :
    reduceB1 ⟨f, 0⟩ (some .secondFractal) k xs = (f :: xs, 0)

-- ChanTest/Step5CompareA.lean:64
theorem item18_start_ge_len_empty (pens : List (Pen P)) (start : Nat) (h : pens.length ≤ start) :
    segmentTrace .main pens start = [] ∧ traceD3 pens start = [] ∧ traceSegMin pens start = []

-- ChanTest/Step5CompareA.lean:74
theorem item19_openRow_eq_main_fallback (ps : List (Pen P)) :
    (openRow 0 0 ps).map (fun r => r.seg) =
      (sizes ps.length).reverse.findSome? (fun n => segmentOfPens 0 none (ps.take n))

-- ChanTest/Step5CompareA.lean:97
theorem item12_tie6_valid_and_diff :
    pTie6.length = 6 ∧
    penSummaryRat pTie6 = expectedSummaryRat .up (toRatList vTie6) ∧
    pTie6.IsChain links ∧
    runC1 pTie6 0 = [(0, 3, some .noGap), (3, 6, none)] ∧
    runSegMin pTie6 0 = [(0, 3, some .noGap), (3, 6, none)] ∧
    runD3 pTie6 0 = [(0, 5, none)] ∧
    runGateNext pTie6 0 = [(0, 5, none)]

-- ChanTest/Step5CompareA.lean:109
theorem item2_witness_79_upper :
    runC1 q79_upper 0 = [(0, 11, none)] ∧
    runV2 q79_upper 0 = [(0, 11, none)] ∧
    runD3 q79_upper 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] ∧
    runSegMin q79_upper 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]

-- ChanTest/Step5CompareA.lean:117
theorem item4_witness_81_g :
    runC1 q81_1g 0 = [(0, 9, none)] ∧
    runV4 q81_1g 0 = [(0, 9, none)] ∧
    runD3 q81_1g 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] ∧
    runSegMin q81_1g 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] ∧
    runC1 q81_2g 0 = [(0, 9, none)] ∧
    runV4 q81_2g 0 = [(0, 9, none)] ∧
    runD3 q81_2g 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] ∧
    runSegMin q81_2g 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]

-- ChanTest/Step5CompareA.lean:130
theorem item5_d3_row_vs_segMinTrace_high :
    ((traceD3 q79_upper 0)[1]?.map (fun r => r.seg.toSeg.range.hi) = some 11) ∧
    ((segMinTrace q79_upper 0)[1]?.map (fun s => s.toSeg.range.hi) = some 12)

-- ChanTest/Step5CompareA.lean:136
theorem item10_witness_79_upper :
    runV10 q79_upper 0 = [(0, 3, some .noGap), (3, 10, none)] ∧
    runD3 q79_upper 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] ∧
    runSegMin q79_upper 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]

-- ChanTest/Step5CompareA.lean:143
theorem item13_witness_79_lower :
    runV13 q79_lower 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] ∧
    runD3 q79_lower 0 = [(0, 3, some .noGap), (3, 10, none)] ∧
    runSegMin q79_lower 0 = [(0, 3, some .noGap), (3, 10, none)]

-- ChanTest/Step5CompareA.lean:154
theorem item7_main_rewrite_12pen :
    pMainRw12.length = 12 ∧
    penSummaryRat pMainRw12 = expectedSummaryRat .up (toRatList vMainRw12) ∧
    pMainRw12.IsChain links ∧
    runC1 (pMainRw12.take 11) 0 = [(0, 7, some .noGap), (7, 10, none)] ∧
    runC1 pMainRw12 0 = [(0, 3, some .noGap), (3, 12, none)]

-- ChanTest/Step5CompareA.lean:170
theorem item17_v17_rewrite_and_cause4_13pen :
    pV17Rw13.length = 13 ∧
    penSummaryRat pV17Rw13 = expectedSummaryRat .up (toRatList vV17Rw13) ∧
    pV17Rw13.IsChain links ∧
    runV17 (pV17Rw13.take 12) 0 = [(0, 7, some .noGap), (7, 12, none)] ∧
    runV17 pV17Rw13 0 = [(0, 3, some .secondFractal), (3, 10, some .noGap), (10, 13, none)] ∧
    runSegMin pV17Rw13 0 = [(0, 7, some .noGap), (7, 12, none)] ∧
    runC1 pV17Rw13 0 = [(0, 3, some .secondFractal), (3, 10, some .noGap), (10, 13, none)]

-- ChanTest/Step5CompareA.lean:189
theorem cause1_and_v12b_diff_8pen :
    pCause1_8.length = 8 ∧
    penSummaryRat pCause1_8 = expectedSummaryRat .up (toRatList vCause1_8) ∧
    pCause1_8.IsChain links ∧
    runSegMin pCause1_8 0 = [(0, 3, some .noGap), (3, 8, none)] ∧
    runC1 pCause1_8 0 = [(0, 7, none)] ∧
    runV12b pCause1_8 0 = [(0, 7, none)]

-- ChanTest/Step5CompareA.lean:205
theorem cause2_only_diff_9pen :
    pCause2_9.length = 9 ∧
    penSummaryRat pCause2_9 = expectedSummaryRat .up (toRatList vCause2_9) ∧
    pCause2_9.IsChain links ∧
    runSegMin pCause2_9 0 = [(0, 3, some .noGap), (3, 8, none)] ∧
    runC1 pCause2_9 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 9, none)]

-- ChanTest/Step5CompareA.lean:220
theorem cause3_only_diff_9pen :
    pCause3_9.length = 9 ∧
    penSummaryRat pCause3_9 = expectedSummaryRat .up (toRatList vCause3_9) ∧
    pCause3_9.IsChain links ∧
    runSegMin pCause3_9 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] ∧
    runC1 pCause3_9 0 = [(0, 9, none)]

-- ChanTest/Step5CompareA.lean:234
theorem segMin_vs_v12aSweep_11pen :
    pSmVsSw11.length = 11 ∧
    penSummaryRat pSmVsSw11 = expectedSummaryRat .up (toRatList vSmVsSw11) ∧
    pSmVsSw11.IsChain links ∧
    runSegMin pSmVsSw11 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] ∧
    runV12aSweep pSmVsSw11 0 = [(0, 3, some .noGap), (3, 10, none)]

```

