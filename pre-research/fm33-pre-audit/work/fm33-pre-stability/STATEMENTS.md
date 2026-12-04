# 新增定理：完整声明

## NEW4/ChanExplore/ByTime.lean

```lean
theorem idx_project (cfg : SegRuleConfig) (d : Dir) (before after : List (Pen P)) :
    (segmentBreakIdx cfg d before after).map Prod.snd = segmentBreak cfg d before after
```

```lean
theorem next_time_persists (cfg : SegRuleConfig) (i : Nat) {xs ys : List (Pen P)}
    (hp : xs <+: ys) {s : Segment P} (hs : s.endedBy.isSome)
    (hx : nextSegmentByTime cfg i xs = some s) : nextSegmentByTime cfg i ys = some s
```

```lean
theorem walk_prefix (next : Nat → List (Pen P) → Option (Segment P))
    (keep : ∀ i {xs ys : List (Pen P)}, xs <+: ys → ∀ {s : Segment P},
      s.endedBy.isSome → next i xs = some s → next i ys = some s)
    (i f g : Nat) {xs ys : List (Pen P)} (hp : xs <+: ys) (hfg : f ≤ g) :
    confirmed (walkWith next i xs f) <+: confirmed (walkWith next i ys g)
```

```lean
theorem S1 (cfg : SegRuleConfig) (pens : List (Pen P)) (k start : Nat) :
    confirmed (segmentTraceByTime cfg (pens.take k) start) <+:
      confirmed (segmentTraceByTime cfg pens start)
```

## NEW4/ChanExplore/ClockSpec.lean

```lean
theorem inits_clock {A B : Type _} (xs : List A) (f : List A → Option B) (b : B) :
    xs.inits.findSome? f = some b ↔
    ∃ t ≤ xs.length, f (xs.take t) = some b ∧ ∀ j < t, f (xs.take j) = none
```

```lean
theorem idx_first_iff (cfg : SegRuleConfig) (d : Dir) (before after : List (Pen P))
    (t : Nat) (r : SegTermKind) :
    segmentBreakIdx cfg d before after = some (t,r) ↔
    t ≤ after.length ∧ segmentBreak cfg d before (after.take t) = some r ∧
      ∀ j < t, segmentBreak cfg d before (after.take j) = none
```

```lean
theorem time_winner_iff (cfg : SegRuleConfig) (i : Nat) (xs : List (Pen P))
    (s : Segment P) (hs : s.endedBy.isSome) :
    nextSegmentByTime cfg i xs = some s ↔
    ∃ t ≤ xs.length, atTime cfg i (xs.take t) = some s ∧
      ∀ j < t, atTime cfg i (xs.take j) = none
```

```lean
theorem pos_at_time (cfg : SegRuleConfig) (i : Nat) (p : Pen P) (ps : List (Pen P))
    (s : Segment P) :
    atTime cfg i (p::ps) = some s ↔ ∃ j < ((p::ps).length-1)/2,
      cand cfg i p.dir (p::ps) (width j) = some s ∧
      ∀ l < j, cand cfg i p.dir (p::ps) (width l) = none
```

## NEW4/ChanExplore/Extreme.lean

```lean
theorem observe_wall (d : Dir) (kind : SegTermKind) (tip base : P) (i : Nat)
    (u v : List (FeatureElem P)) (a b : Bool) (xs ys : List (Pen P))
    (hit : ∃ p ∈ xs, advances d tip p.stop.pivot.extreme = true) :
    observeBreak d kind tip base i u v a b (xs++ys) =
      observeBreak d kind tip base i u v a b xs
```

```lean
theorem seg_facts (i : Nat) (r : Option SegTermKind) (xs : List (Pen P)) (s : Segment P)
    (h : segmentOfPens i r xs = some s) :
    xs = s.a :: s.b :: s.c :: s.more ∧ s.endedBy = r
```

```lean
theorem cand_facts (bc : BreakConfirmRule) (i : Nat) (d : Dir) (xs : List (Pen P))
    (n : Nat) (s : Segment P) (h : cand ⟨bc,.extremeVertex⟩ i d xs n = some s) :
    isExtremeVertex d (xs.take n) = true ∧
    (xs.take n).IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) ∧
    n+3 ≤ xs.length
```

```lean
theorem newer_tip (d : Dir) (xs : List (Pen P)) (u v : Nat)
    (huv : u < v) (hv : v < xs.length)
    (he : isExtremeVertex d (xs.take (v+1)) = true) (hd : xs[u].dir = d) :
    advances d xs[u].stop.pivot.extreme xs[v].stop.pivot.extreme = true
```

```lean
theorem break_wall (cfg : SegRuleConfig) (d : Dir) (left : List (Pen P))
    (f a b : Pen P) (rest ys : List (Pen P))
    (h : f.dir = d ∨ ∃ p ∈ a::b::rest, advances d f.start.pivot.extreme p.stop.pivot.extreme = true) :
    segmentBreak cfg d left ((f::a::b::rest)++ys) = segmentBreak cfg d left (f::a::b::rest)
```

```lean
theorem wall_after_f (cfg : SegRuleConfig) (d : Dir) (left : List (Pen P))
    (f a : Pen P) (rest ys : List (Pen P))
    (h : f.dir = d ∨ ∃ p ∈ a::rest, advances d f.start.pivot.extreme p.stop.pivot.extreme = true) :
    segmentBreak cfg d left ((f::a::rest)++ys) = segmentBreak cfg d left (f::a::rest)
```

```lean
theorem freeze_at_vertex (bc : BreakConfirmRule) (i : Nat) (d : Dir) (xs ys : List (Pen P))
    (u v : Nat) (huv : u+1 < v) (hv : v < xs.length)
    (he : isExtremeVertex d (xs.take (v+1)) = true)
    (hc : (xs.take (v+1)).IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot)) :
    cand ⟨bc,.extremeVertex⟩ i d (xs++ys) (u+1) =
      cand ⟨bc,.extremeVertex⟩ i d xs (u+1)
```

```lean
theorem extreme_freeze (bc : BreakConfirmRule) (i : Nat) (d : Dir) (xs ys : List (Pen P))
    (u v : Nat) (huv : u+1 < v) (s : Segment P)
    (winner : cand ⟨bc,.extremeVertex⟩ i d xs (v+1) = some s) :
    cand ⟨bc,.extremeVertex⟩ i d (xs++ys) (u+1) =
      cand ⟨bc,.extremeVertex⟩ i d xs (u+1)
```

## NEW4/ChanExplore/Position.lean

```lean
theorem range_winner {A : Type _} (f : Nat → Option A) (m : Nat) (s : A) :
    (List.range m).findSome? f = some s ↔
      ∃ j < m, f j = some s ∧ ∀ l < j, f l = none
```

```lean
theorem next_display (cfg : SegRuleConfig) (i : Nat) (p : Pen P) (ps : List (Pen P)) :
    nextSegment cfg i (p::ps) =
      ((List.range (((p::ps).length-1)/2)).findSome? (fun j => cand cfg i p.dir (p::ps) (width j))).orElse
        (fun _ => ((List.range (((p::ps).length-1)/2)).map width).reverse.findSome?
          (fun n => segmentOfPens i none ((p::ps).take n)))
```

```lean
theorem find_of_next (cfg : SegRuleConfig) (i : Nat) (p : Pen P) (ps : List (Pen P)) (s : Segment P)
    (hs : s.endedBy.isSome) (hn : nextSegment cfg i (p::ps) = some s) :
    (List.range (((p::ps).length-1)/2)).findSome?
      (fun j => cand cfg i p.dir (p::ps) (width j)) = some s
```

```lean
theorem cand_append (cfg : SegRuleConfig) (i : Nat) (d : Dir) (xs ys : List (Pen P))
    (n : Nat) (hn : n ≤ xs.length) (s : Segment P) (h : cand cfg i d xs n = some s) :
    cand cfg i d (xs++ys) n = some s
```

```lean
theorem next_extreme_persists (bc : BreakConfirmRule) (i : Nat) {xs ys : List (Pen P)}
    (hp : xs <+: ys) {s : Segment P} (hs : s.endedBy.isSome)
    (hx : nextSegment ⟨bc,.extremeVertex⟩ i xs = some s) :
    nextSegment ⟨bc,.extremeVertex⟩ i ys = some s
```

```lean
theorem original_walk (cfg : SegRuleConfig) (i : Nat) (xs : List (Pen P)) (f : Nat) :
    segmentTrace.walk cfg i xs f = walkWith (nextSegment cfg) i xs f
```

```lean
theorem S2 (bc : BreakConfirmRule) (pens : List (Pen P)) (k start : Nat) :
    confirmed (segmentTrace ⟨bc,.extremeVertex⟩ (pens.take k) start) <+:
      confirmed (segmentTrace ⟨bc,.extremeVertex⟩ pens start)
```

## NEW4/ChanExplore/Race.lean

```lean
theorem cand_length (cfg : SegRuleConfig) (i : Nat) (d : Dir) (xs : List (Pen P))
    (n : Nat) (s : Segment P) (hn : n ≤ xs.length) (hit : cand cfg i d xs n = some s) :
    3+s.more.length = n
```

```lean
theorem step_race (cfg : SegRuleConfig) (i : Nat) {xs ys : List (Pen P)} (hp : xs <+: ys)
    (s : Segment P) (hs : s.endedBy.isSome) (old : nextSegment cfg i xs = some s) :
    nextSegment cfg i ys = some s ↔ ¬ smaller cfg i ys s
```

```lean
theorem walk_race (cfg : SegRuleConfig) (i f g : Nat) {xs ys : List (Pen P)}
    (hp : xs <+: ys) (hfg : f ≤ g) :
    (confirmed (walkWith (nextSegment cfg) i xs f) <+:
      confirmed (walkWith (nextSegment cfg) i ys g)) ↔ ¬ racesAlong cfg i xs ys f
```

```lean
theorem S3 (cfg : SegRuleConfig) (pens : List (Pen P)) (k : Nat) :
    (¬ confirmed (segmentTrace cfg (pens.take k) 0) <+: confirmed (segmentTrace cfg pens 0)) ↔
      racesAlong cfg 0 (pens.take k) pens (pens.take k).length
```

## NEW4/ChanExplore/Minimum.lean

```lean
theorem cand_room (cfg : SegRuleConfig) (i : Nat) (d : Dir) (xs : List (Pen P))
    (n : Nat) (s : Segment P) (h : cand cfg i d xs n = some s) : n+3 ≤ xs.length
```

```lean
theorem race_nine (cfg : SegRuleConfig) (i fuel : Nat) {xs ys : List (Pen P)}
    (hp : xs <+: ys) (race : racesAlong cfg i xs ys fuel) : 9 ≤ ys.length
```

```lean
theorem S5_lower (cfg : SegRuleConfig) (pens : List (Pen P)) (k : Nat)
    (h : ¬ confirmed (segmentTrace cfg (pens.take k) 0) <+: confirmed (segmentTrace cfg pens 0)) :
    9 ≤ pens.length
```

## NEW4/ChanTest/StabilityWitnesses.lean

```lean
theorem first_first : clockAt short 3 = some (12,.noGap) ∧
    clockAt short 7 = some (10,.noGap) ∧ loyal short (pens short) = true
```

```lean
theorem short_views : views (pens short) =
    ([(0,3,"N"),(3,9,"O")],[(0,7,"N"),(7,5,"O")],[(0,3,"N"),(3,9,"O")]) ∧
    fmt (closed .main ((pens short).take 10)) = [(0,7,"N")] ∧ anyRewrite short = true
```

```lean
theorem diff8_views : views (pens diff8) =
    ([(0,5,"N"),(5,3,"O")],[(0,5,"N"),(5,3,"O")],[(0,5,"O")])
```

```lean
theorem shadowed : clockAt shadow 5 = some (10,.noGap) ∧ clockAt shadow 9 = some (18,.noGap) ∧
    clockAt shadow 13 = some (16,.noGap) ∧
    ([5,9,13].all fun n => (eligible .main 0 n (pens shadow)).isSome) = true ∧
    anyRewrite shadow = false
```

```lean
theorem bare_nine : loose.length = 9 ∧ fmt (closed .main (loose.take 8)) = [(0,5,"N")] ∧
    views loose = ([(0,3,"N")],[(0,5,"N"),(5,3,"O")],[(0,3,"N")])
```

```lean
theorem bare_not_prefix : ¬ closed .main (loose.take 8) <+: closed .main loose
```

```lean
theorem two_gates_alone : isExtremeVertex .up (bareGates.take 3) = true ∧
    isExtremeVertex .up bareGates = true ∧
    (bareGates.map fun p => p.stop.pivot.extreme) = [2,1,9,1,5]
```

```lean
theorem S5_bare_min :
    IsLeast {n : Nat | ∃ ps : List (Pen Int), ps.length = n ∧
      ∃ k, ¬ closed .main (ps.take k) <+: closed .main ps} 9
```

```lean
theorem S5_line_witness : (pens short).length = 12 ∧ loyal short (pens short) = true ∧
    ¬ closed .main ((pens short).take 10) <+: closed .main (pens short)
```
