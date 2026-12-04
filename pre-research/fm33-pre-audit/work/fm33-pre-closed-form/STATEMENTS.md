# 全部 56 条 Lean 声明

按源文件顺序列出，含私有归纳引理。共享环境为 `{P : Type _} [LinearOrder P]`；`ChanTest/ClosedWitnesses.lean` 为整数实例。

[single_step](NEW4/ChanExplore/Closed.lean#L16)

```lean
theorem single_step (d : Dir) (m e : FeatureElem P)
    (cap : advances d (near d m.range) (near d e.range) = false) :
    let u := pushFeature d e [m]
    (rightTurn d u = true ↔ near d e.range ≠ near d m.range ∧
      advances d.flip (far d m.range) (far d e.range) = true) ∧
    (rightTurn d u = false → ∃ n, u = [n] ∧ near d n.range = near d m.range ∧
      far d n.range = liftL d (far d m.range) (far d e.range))
```

[forward_fits](NEW4/ChanExplore/Closed.lean#L36)

```lean
theorem forward_fits (d : Dir) (p : Pen P) (hd : p.dir ≠ d)
    (h : advances p.dir p.start.pivot.extreme p.stop.pivot.extreme = true) : fits d p
```

[valid_forward](NEW4/ChanExplore/Closed.lean#L41)

```lean
theorem valid_forward (p : Pen P) (r : PenRule) (bars : List (MergedBar P))
    (h : ValidPenPair r bars p.start.pivot p.stop.pivot) :
    advances p.dir p.start.pivot.extreme p.stop.pivot.extreme = true
```

[connected_valid_forward](NEW4/ChanExplore/Closed.lean#L50)

```lean
theorem connected_valid_forward (r : PenRule) (bars : List (MergedBar P))
    (a : RetainedFractal P) (xs : List (LocalFractal P))
    (h : (a.pivot::xs).IsChain (ValidPenPair r bars)) :
    ∀ p ∈ connectPivots a xs, advances p.dir p.start.pivot.extreme p.stop.pivot.extreme = true
```

[main_latched](NEW4/ChanExplore/Closed.lean#L65)

```lean
theorem main_latched (d : Dir) (tip base : P) (xs : List (Pen P)) (i : Nat)
    (u v : List (FeatureElem P)) (c : Bool) :
    observeBreak d .noGap tip base i u v true c xs = scanMain d tip base xs
```

[step_of_pen](NEW4/ChanExplore/Closed.lean#L74)

```lean
private theorem step_of_pen (d : Dir) (tip L : P) (m : FeatureElem P) (p : Pen P) (i : Nat)
    (hn : near d m.range = tip) (hf : far d m.range = L) (hp : fits d p)
    (cap : advances d tip p.start.pivot.extreme = false) :
    let u := pushFeature d (elem p i) [m]
    (rightTurn d u = true ↔ p.start.pivot.extreme ≠ tip ∧ advances d.flip L p.stop.pivot.extreme = true) ∧
    (rightTurn d u = false → ∃ n, u = [n] ∧ near d n.range = tip ∧
      far d n.range = liftL d L p.stop.pivot.extreme)
```

[fracAux](NEW4/ChanExplore/Closed.lean#L86)

```lean
private theorem fracAux (d : Dir) (tip base : P) (xs : List (Pen P)) (a : Pen P)
    (cap : advances d tip a.stop.pivot.extreme = false)
    (hc : (a :: xs).IsChain links) (hg : geometry d xs)
    (L : P) (m : FeatureElem P)
    (hn : near d m.range = tip) (hf : far d m.range = L)
    (i : Nat) (v : List (FeatureElem P)) (c : Bool) :
    observeBreakFractal d .noGap tip base i [m] v false c xs = scanFractal d tip L xs
```

[T2](NEW4/ChanExplore/Closed.lean#L133)

```lean
theorem T2 (d : Dir) (f : Pen P) (xs : List (Pen P)) (i j : Nat)
    (hc : (f :: xs).IsChain links) (hg : geometry d (f :: xs)) (hr : f.dir ≠ d) :
    observeBreakFractal d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs =
      scanFractal d f.start.pivot.extreme f.stop.pivot.extreme xs
```

[rawStep](NEW4/ChanExplore/RawMain.lean#L12)

```lean
private theorem rawStep (d : Dir) (t b : P) (m : FeatureElem P) (p : Pen P) (i : Nat)
    (hm : room d t b m)
    (hs : advances d t p.start.pivot.extreme = false)
    (he : advances d t p.stop.pivot.extreme = false) :
    let u := pushFeature d (elem p i) [m]
    (advances d.flip b p.stop.pivot.extreme = true → p.start.pivot.extreme ≠ t → rightTurn d u = true) ∧
    (rightTurn d u = false → ∃ n, u = [n] ∧ room d t b n)
```

[rawAux](NEW4/ChanExplore/RawMain.lean#L32)

```lean
private theorem rawAux (d : Dir) (t b : P) (a : Pen P) (xs : List (Pen P)) (i : Nat)
    (m : FeatureElem P) (v : List (FeatureElem P)) (c : Bool)
    (hc : (a :: xs).IsChain follows) (hm : room d t b m)
    (cap : a.dir = d → advances d t a.stop.pivot.extreme = false) :
    observeBreak d .noGap t b i [m] v false c xs = scanMain d t b xs
```

[T1](NEW4/ChanExplore/RawMain.lean#L71)

```lean
theorem T1 (d : Dir) (f : Pen P) (xs : List (Pen P)) (i j : Nat)
    (hc : (f::xs).IsChain follows) (hr : f.dir ≠ d) :
    observeBreak d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs =
      scanMain d f.start.pivot.extreme f.stop.pivot.extreme xs
```

[mainIdx_spec](NEW4/ChanExplore/Compare.lean#L6)

```lean
theorem mainIdx_spec (d : Dir) (t b : P) (i : Nat) (xs : List (Pen P)) :
    (mainIdx d t b i xs).map (fun _ => SegTermKind.noGap) = scanMain d t b xs
```

[fracIdx_spec](NEW4/ChanExplore/Compare.lean#L13)

```lean
theorem fracIdx_spec (d : Dir) (t L : P) (i : Nat) (xs : List (Pen P)) :
    (fracIdx d t L i xs).map (fun _ => SegTermKind.noGap) = scanFractal d t L xs
```

[mainIdx_lower](NEW4/ChanExplore/Compare.lean#L20)

```lean
theorem mainIdx_lower (d : Dir) (t b : P) (i k : Nat) (xs : List (Pen P))
    (h : mainIdx d t b i xs = some k) : i ≤ k
```

[earlier](NEW4/ChanExplore/Compare.lean#L35)

```lean
private theorem earlier (d : Dir) (t b L : P) (i k : Nat) (xs : List (Pen P))
    (hL : advances d.flip b L = false) (nt : noTie d t xs) (h : mainIdx d t b i xs = some k) :
    ∃ j ≤ k, fracIdx d t L i xs = some j
```

[T3](NEW4/ChanExplore/Compare.lean#L67)

```lean
theorem T3 (d : Dir) (tip base : P) (xs : List (Pen P)) (k : Nat)
    (nt : noTie d tip xs) (h : mainIdx d tip base 0 xs = some k) :
    ∃ j ≤ k, fracIdx d tip base 0 xs = some j
```

[agree](NEW4/ChanExplore/Compare.lean#L79)

```lean
private theorem agree (d : Dir) (t b : P) (i : Nat) (xs : List (Pen P))
    (nt : noTie d t xs) (ni : noInner d b (beforeHit d t b i xs)) :
    mainIdx d t b i xs = fracIdx d t b i xs
```

[T4](NEW4/ChanExplore/Compare.lean#L107)

```lean
theorem T4 (d : Dir) (tip base : P) (xs : List (Pen P))
    (nt : noTie d tip xs) (ni : noInner d base (beforeHit d tip base 0 xs)) :
    mainIdx d tip base 0 xs = fracIdx d tip base 0 xs ∧
    scanMain d tip base xs = scanFractal d tip base xs
```

[no_opposite](NEW4/ChanExplore/Compare.lean#L119)

```lean
private theorem no_opposite (d : Dir) (t b L : P) (i : Nat) (xs : List (Pen P))
    (h : ∀ p ∈ xs, p.dir = d) :
    mainIdx d t b i xs = none ∧ fracIdx d t L i xs = none
```

[one_opposite](NEW4/ChanExplore/Compare.lean#L130)

```lean
theorem one_opposite (d : Dir) (t b : P) (i : Nat) (xs : List (Pen P))
    (nt : noTie d t xs) (one : (xs.filter (fun p => p.dir ≠ d)).length ≤ 1) :
    mainIdx d t b i xs = fracIdx d t b i xs
```

[merge_range](NEW4/ChanExplore/Lattice.lean#L7)

```lean
theorem merge_range (d : Dir) (a b : MergedBar P) :
    (mergePair d a b).range = barOp d a.range b.range
```

[join_coords](NEW4/ChanExplore/Lattice.lean#L11)

```lean
theorem join_coords (a b : Bar P) :
    ((barOp .up a b).lo,(barOp .up a b).hi) = (max a.lo b.lo,max a.hi b.hi) := rfl
#print axioms join_coords
theorem meet_coords (a b : Bar P) :
    ((barOp .down a b).lo,(barOp .down a b).hi) = (min a.lo b.lo,min a.hi b.hi) := rfl
#print axioms meet_coords
theorem barOp_assoc (d : Dir) (a b c : Bar P) :
    barOp d (barOp d a b) c = barOp d a (barOp d b c)
```

[meet_coords](NEW4/ChanExplore/Lattice.lean#L14)

```lean
theorem meet_coords (a b : Bar P) :
    ((barOp .down a b).lo,(barOp .down a b).hi) = (min a.lo b.lo,min a.hi b.hi) := rfl
#print axioms meet_coords
theorem barOp_assoc (d : Dir) (a b c : Bar P) :
    barOp d (barOp d a b) c = barOp d a (barOp d b c)
```

[barOp_assoc](NEW4/ChanExplore/Lattice.lean#L17)

```lean
theorem barOp_assoc (d : Dir) (a b c : Bar P) :
    barOp d (barOp d a b) c = barOp d a (barOp d b c)
```

[barOp_comm](NEW4/ChanExplore/Lattice.lean#L21)

```lean
theorem barOp_comm (d : Dir) (a b : Bar P) : barOp d a b = barOp d b a
```

[barOp_idem](NEW4/ChanExplore/Lattice.lean#L24)

```lean
theorem barOp_idem (d : Dir) (a : Bar P) : barOp d a a = a
```

[source_tie_not_comm](NEW4/ChanExplore/Lattice.lean#L27)

```lean
theorem source_tie_not_comm :
    let r : Bar Nat := ⟨0,0,le_rfl⟩
    mergePair .up (.singleton r 0) (.singleton r 1) ≠ mergePair .up (.singleton r 1) (.singleton r 0)
```

[inclusion_iff](NEW4/ChanExplore/Lattice.lean#L32)

```lean
theorem inclusion_iff (a b : Bar P) :
    hasInclusion a b ↔ ¬a.strictUp b ∧ ¬a.strictDown b
```

[along_merge](NEW4/ChanExplore/Lattice.lean#L38)

```lean
theorem along_merge (d : Dir) (a b c : Bar P) (h : along d a b) : along d a (barOp d b c)
```

[along_free](NEW4/ChanExplore/Lattice.lean#L41)

```lean
private theorem along_free (d : Dir) (a b : Bar P) (h : along d a b) : ¬hasInclusion a b
```

[new_along](NEW4/ChanExplore/Lattice.lean#L44)

```lean
private theorem new_along (a b : Bar P) (h : ¬hasInclusion a b) :
    along (if a.hi < b.hi then .up else .down) a b
```

[norm_loop](NEW4/ChanExplore/Lattice.lean#L55)

```lean
private theorem norm_loop (i : Nat) (d : Dir) (acc : List (MergedBar P)) (a : MergedBar P)
    (xs : List (Bar P)) (h : consistent d acc a) :
    IsInclusionFree (klineNormalize.loop i d acc a xs)
```

[normalize_free](NEW4/ChanExplore/Lattice.lean#L79)

```lean
theorem normalize_free (cfg : InitIncludePolicy) (xs : List (Bar P)) :
    IsInclusionFree (klineNormalize cfg xs)
```

[loop_snoc](NEW4/ChanExplore/Lattice.lean#L89)

```lean
private theorem loop_snoc (i : Nat) (d : Dir) (acc : List (MergedBar P)) (a : MergedBar P)
    (xs : List (Bar P)) (b : Bar P) :
    lastEdit (.singleton b (i+xs.length)) (klineNormalize.loop i d acc a xs)
      (klineNormalize.loop i d acc a (xs++[b]))
```

[normalize_snoc](NEW4/ChanExplore/Lattice.lean#L105)

```lean
theorem normalize_snoc (cfg : InitIncludePolicy) (xs : List (Bar P)) (b : Bar P) :
    lastEdit (.singleton b xs.length) (klineNormalize cfg xs) (klineNormalize cfg (xs++[b]))
```

[push_free](NEW4/ChanExplore/Lattice.lean#L114)

```lean
private theorem push_free (d : Dir) (e : FeatureElem P) (xs : List (FeatureElem P))
    (h : stackFree xs) : stackFree (pushFeature d e xs)
```

[fold_free](NEW4/ChanExplore/Lattice.lean#L126)

```lean
private theorem fold_free (d : Dir) (xs acc : List (FeatureElem P)) (h : stackFree acc) :
    stackFree (xs.foldl (fun s e => pushFeature d e s) acc)
```

[std_free](NEW4/ChanExplore/Lattice.lean#L132)

```lean
theorem std_free (d : Dir) (xs : List (FeatureElem P)) : FeatFree (stdFeatureSeq d xs none)
```

[std_split_free](NEW4/ChanExplore/Lattice.lean#L137)

```lean
theorem std_split_free (d : Dir) (xs : List (FeatureElem P)) (i : Nat) :
    ∃ l r, stdFeatureSeq d xs (some i) = l ++ r ∧ FeatFree l ∧ FeatFree r
```

[std_backtracks](NEW4/ChanExplore/Lattice.lean#L143)

```lean
theorem std_backtracks :
    let a := fi 2 3 (by decide) 0; let b := fi 0 1 (by decide) 1; let c := fi 0 4 (by decide) 2
    ¬(stdFeatureSeq .up [a,b]).dropLast <+: stdFeatureSeq .up [a,b,c]
```

[split_not_free](NEW4/ChanExplore/Lattice.lean#L147)

```lean
theorem split_not_free :
    ¬FeatFree (stdFeatureSeq .up [fi 0 1 (by decide) 0, fi 0 1 (by decide) 1] (some 1))
```

[normalize_prefix](NEW4/ChanExplore/Lattice.lean#L155)

```lean
theorem normalize_prefix (cfg : InitIncludePolicy) (xs : List (Bar P)) (b : Bar P) :
    (klineNormalize cfg xs).dropLast <+: klineNormalize cfg (xs ++ [b])
```

[backtrack_minimal](NEW4/ChanExplore/Lattice.lean#L162)

```lean
theorem backtrack_minimal (d : Dir) (xs : List (FeatureElem P)) (c : FeatureElem P) (h : xs.length ≤ 1) :
    (stdFeatureSeq d xs).dropLast <+: stdFeatureSeq d (xs ++ [c])
```

[same](NEW4/ChanExplore/Stability.lean#L7)

```lean
private theorem same {α : Type _} (x : Option α) : persists x x := fun _ h => h
#print axioms same
private theorem branch {α : Type _} (c : Prop) [Decidable c] {x y x' y' : Option α}
    (h : persists x x') (g : persists y y') : persists (if c then x else y) (if c then x' else y')
```

[branch](NEW4/ChanExplore/Stability.lean#L9)

```lean
private theorem branch {α : Type _} (c : Prop) [Decidable c] {x y x' y' : Option α}
    (h : persists x x') (g : persists y y') : persists (if c then x else y) (if c then x' else y')
```

[observe_append](NEW4/ChanExplore/Stability.lean#L14)

```lean
theorem observe_append (d : Dir) (kind k : SegTermKind) (tip base : P) (i : Nat)
    (u v : List (FeatureElem P)) (a b : Bool) (xs ys : List (Pen P))
    (h : observeBreak d kind tip base i u v a b xs = some k) :
    observeBreak d kind tip base i u v a b (xs ++ ys) = some k
```

[segmentBreak_append](NEW4/ChanExplore/Stability.lean#L29)

```lean
theorem segmentBreak_append (cfg : SegRuleConfig) (d : Dir) (before xs ys : List (Pen P))
    (k : SegTermKind) (h : segmentBreak cfg d before xs = some k) :
    segmentBreak cfg d before (xs++ys) = some k
```

[tied_witness](NEW4/ChanTest/ClosedWitnesses.lean#L14)

```lean
theorem tied_witness : compareAt [0,2,1,2,0] 1 = (some 1,none)
```

[tied_minimal_slice](NEW4/ChanTest/ClosedWitnesses.lean#L16)

```lean
theorem tied_minimal_slice : compareAt [2,1,2,0] 0 = (some 1,none)
```

[inner_no_tie](NEW4/ChanTest/ClosedWitnesses.lean#L18)

```lean
theorem inner_no_tie : ((pens [3,0,2,1,2,0]).drop 1).all (fun p => p.dir = .up || p.start.pivot.extreme ≠ 3) = true
```

[inner_witness](NEW4/ChanTest/ClosedWitnesses.lean#L20)

```lean
theorem inner_witness : compareAt [3,0,2,1,2,0] 0 = (none,some 3)
```

[raw_T2_failure](NEW4/ChanTest/ClosedWitnesses.lean#L25)

```lean
theorem raw_T2_failure :
    (match rawTail with
    | f::ys =>
      decide ((f::ys).IsChain (fun p q => p.dir ≠ q.dir ∧ p.stop.pivot = q.start.pivot) ∧
      f.dir ≠ .up ∧ f.start.pivot.extreme = 4 ∧ f.stop.pivot.extreme = 2 ∧
      observeBreakFractal .up .noGap 4 2 4 [elem f 3] [] false false ys = some .noGap ∧
      scanFractal .up 4 2 ys = none)
    | [] => false) = true
```

[candidate_race](NEW4/ChanTest/ClosedWitnesses.lean#L37)

```lean
theorem candidate_race : candidate 3 10 = none ∧ candidate 7 10 = some .noGap ∧
    candidate 3 15 = some .secondFractal ∧ candidate 7 15 = some .noGap
```

[later_loyal](NEW4/ChanTest/ClosedWitnesses.lean#L41)

```lean
theorem later_loyal : loyal laterPrices (pens laterPrices) = true
```

[earlier_replaces](NEW4/ChanTest/ClosedWitnesses.lean#L43)

```lean
theorem earlier_replaces : ends 10 = [(0,7)] ∧ ends 15 = [(0,3),(3,9)]
```

[trace_not_prefix](NEW4/ChanTest/ClosedWitnesses.lean#L45)

```lean
theorem trace_not_prefix :
    let ps := pens laterPrices
    ¬(closed .main (ps.take 10) <+: closed .main ps)
```
