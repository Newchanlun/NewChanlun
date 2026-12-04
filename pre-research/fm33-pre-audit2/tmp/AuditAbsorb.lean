import ChanExplore.AbsorbProof
import ChanTest.AbsorbEval
import ChanTest.ClosedFixtures
import Chan.Defs.Base.Instance
import Mathlib.Algebra.Order.Ring.Rat

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order FM33 FM33.Absorb

-- 1. Independent axiom audit of all 19 theorems in AbsorbProof.lean
#print axioms FM33.Absorb.pen_sep
#print axioms FM33.Absorb.dir_next
#print axioms FM33.Absorb.other_dir
#print axioms FM33.Absorb.lift_stop
#print axioms FM33.Absorb.locate
#print axioms FM33.Absorb.splice_ready
#print axioms FM33.Absorb.cut_located
#print axioms FM33.Absorb.A1_forward
#print axioms FM33.Absorb.idx_shift
#print axioms FM33.Absorb.A1_reverse
#print axioms FM33.Absorb.cap_fits
#print axioms FM33.Absorb.A2
#print axioms FM33.Absorb.fold_before
#print axioms FM33.Absorb.A3
#print axioms FM33.Absorb.third_fixed
#print axioms FM33.Absorb.A4
#print axioms FM33.Absorb.open_empty
#print axioms FM33.Absorb.walk_stable
#print axioms FM33.Absorb.A5

namespace AuditAB

def showDir : Dir → String | .up => "up" | .down => "down"
def showKind : Option SegTermKind → String
  | none => "none"
  | some .noGap => "some .noGap"
  | some .secondFractal => "some .secondFractal"
def fitsB {P : Type _} [LinearOrder P] (d : Dir) (q : Pen P) : Bool :=
  decide (near d q.range = q.start.pivot.extreme ∧ far d q.range = q.stop.pivot.extreme)

-- 2. Verify pushPens uses real Chan.Defs.Base.pushFeature by definitional equality
theorem pushPens_uses_real_pushFeature {P : Type _} [LinearOrder P] (d : Dir) (i : Nat)
    (acc : List (FeatureElem P)) (p : Pen P) (xs : List (Pen P)) :
    pushPens d i acc (p :: xs) =
      pushPens d (i + 1) (if p.dir ≠ d then Chan.Defs.Base.pushFeature d (elem p i) acc else acc) xs :=
  rfl

-- Local copy of Pre079.observeBreakFractal (from fm33-pre-079-check/NEW4/ChanTest/Pre079Eval.lean:15-37)
-- solely for comparison against FM33.observeBreakFractal (Scans.lean:7-29)
def pre079ObserveBreakFractal {P : Type _} [LinearOrder P] (d : Dir) (kind : SegTermKind) (tip base : P) (i : Nat)
    (sameSide second : List (FeatureElem P)) (firstTurn secondTurn : Bool) :
    List (Pen P) → Option SegTermKind
  | [] => none
  | p :: ps =>
    let price := p.stop.pivot.extreme
    let e : FeatureElem P := ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩
    if advances d tip price then none
    else
      let u := if p.dir ≠ d then pushFeature d e sameSide else sameSide
      let v := if p.dir = d then pushFeature d.flip e second else second
      let turned := firstTurn || (match u.reverse with
        | m :: r :: _ => if d = .up then m.range.strictDown r.range else m.range.strictUp r.range
        | _ => false)
      let counter := secondTurn || recentFeatureTurn d.flip v
      match kind with
      | .noGap =>
        if p.dir ≠ d && (turned || p.start.pivot.extreme = tip)
        then some .noGap else pre079ObserveBreakFractal d kind tip base (i+1) u v turned counter ps
      | .secondFractal =>
        if turned && counter then some .secondFractal
        else pre079ObserveBreakFractal d kind tip base (i+1) u v turned counter ps

-- 3. Author's unfinished boundary witnesses from drafts/AbsorbBoundary.lean (fixed type annotations!)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def inspectFixed (prices : List Int) :=
  match FM33.Eval.fromDir .down prices with
  | [] => none
  | f :: xs => do
    let c ← reduce .up f xs
    let tip := f.start.pivot.extreme
    let base := f.stop.pivot.extreme
    return (observeBreakFractal .up .noGap tip base 1 [elem f 0] [] false false xs,
      fracIdx .up tip base 1 xs,
      mainIdx .up tip c.head.stop.pivot.extreme 1 (xs.drop c.extra),
      decide ((f :: xs).IsChain (fun (a b : Pen Int) => a.stop.pivot = b.start.pivot)),
      (f :: xs).all (fun (p : Pen Int) => decide (p.dir = Dir.up) || !advances Dir.up p.start.pivot.extreme p.stop.pivot.extreme),
      xs.all (fun (p : Pen Int) => decide (p.dir = Dir.up) || decide (p.start.pivot.extreme ≠ tip)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem tied_three_check :
    inspectFixed [2, 1, 2, 0] = some (none, none, some 2, true, true, false) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem skew_three_check :
    inspectFixed [4, 2, 1, 3] = some (some .noGap, none, none, true, false, true) := by decide

-- Also check what Pre079.observeBreakFractal returns on [2,1,2,0] vs FM33.observeBreakFractal!
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem tied_three_pre079_vs_fm33 :
    (match FM33.Eval.fromDir .down [2, 1, 2, 0] with
     | f :: xs =>
       (observeBreakFractal .up .noGap f.start.pivot.extreme f.stop.pivot.extreme 1 [elem f 0] [] false false xs,
        pre079ObserveBreakFractal .up .noGap f.start.pivot.extreme f.stop.pivot.extreme 1 [elem f 0] [] false false xs,
        observeBreak .up .noGap f.start.pivot.extreme f.stop.pivot.extreme 1 [elem f 0] [] false false xs)
     | [] => (none, none, none)) = (none, some .noGap, some .noGap) := by decide

-- Check draft's short_impossible compiles cleanly:
theorem short_impossible_check {P : Type _} [LinearOrder P] (d : Dir) (f : Pen P) (xs : List (Pen P))
    (ch : (f :: xs).IsChain links) (hr : f.dir ≠ d) (h : xs.length ≤ 1) :
    let tip := f.start.pivot.extreme; let b := f.stop.pivot.extreme
    fracIdx d tip b 1 xs = none ∧ mainIdx d tip b 1 xs = none ∧
    observeBreakFractal d .noGap tip b 1 [elem f 0] [] false false xs = none := by
  cases xs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons s rest =>
    obtain rfl : rest = [] := by simpa using h
    have sd := other_dir (dir_next (List.isChain_cons_cons.mp ch).1) hr
    simp [fracIdx, mainIdx, observeBreakFractal, sd]

-- 4. Concrete non-trivial satisfiability witness for A1_forward, A1_reverse, A2, A3, A4
--    using [10, 4, 8, 6, 7, 3] (d = .up, f = 10->4, s = 4->8, t = 8->6 absorbed!, u = 6->7, v = 7->3 hits k=4!)
def wPrices : List Int := [10, 4, 8, 6, 7, 3]

def witnessEval : Bool :=
  match FM33.Eval.fromDir .down wPrices with
  | f :: xs =>
    let ch := decide ((f :: xs).IsChain (fun (a b : Pen Int) => a.stop.pivot = b.start.pivot))
    let hr := decide (f.dir ≠ Dir.up)
    let geo := (f :: xs).all (fun (p : Pen Int) => decide (p.dir = Dir.up) || fitsB Dir.up p)
    let nt := xs.all (fun (p : Pen Int) => decide (p.dir = Dir.up) || decide (p.start.pivot.extreme ≠ f.start.pivot.extreme))
    let fi := fracIdx .up f.start.pivot.extreme f.stop.pivot.extreme 1 xs
    match reduce .up f xs with
    | some c =>
      let mi := mainIdx .up c.head.start.pivot.extreme c.head.stop.pivot.extreme 1 (xs.drop c.extra)
      let r2 := reduce .up c.head (xs.drop c.extra)
      let pushed := pushPens .up 1 [elem f 0] (xs.take c.extra)
      ch && hr && geo && nt && (fi == some 4) && (c.extra == 2) && (mi == some 2) &&
        (r2.map (·.extra) == some 0) && (pushed.length == 1) &&
        (pushed.head?.map (·.range) == some c.head.range) &&
        ((c.apply xs)[2]? == (f :: xs)[4]?)
    | none => false
  | [] => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem witness_nontrivial_satisfiable : witnessEval = true := by decide

-- 5. Adversarial test A: Tied input where trace/atTime swallows the confirming pen itself!
--    AND where A1 fails on a tied input where fracIdx IS some 4 (unlike [2,1,2,0] where fracIdx is none!)
--    Prices: [10, 4, 10, 6, 8, 5] -> f=10->4, s=4->10, t=10->6 (tied!), u=6->8, v=8->5 (hits fracIdx=4!)
--    mark skips t (tied), keeps L=4, checks v (5 < 4 false) -> absorbs v itself (extra=4)!
def tieSwallowPrices : List Int := [10, 4, 10, 6, 8, 5]

--    With continuation [10, 4, 10, 6, 8, 5, 9, 7, 8, 4]: A4 ALSO FAILS (second reduce has extra = 2 != 0)!
def tieA4FailPrices : List Int := [10, 4, 10, 6, 8, 5, 9, 7, 8, 4]

-- 6. Adversarial test B: Non-geometry input where links + hr + noTie + A1 hold,
--    but D1 (n.range = c.head.range) FAILS!
--    f=4->1 (down), s=1->2 (up), t=2->3 (down! inverted!), u=3->2 (up! inverted!), v=2->1 (down)
--    Wait: t.stop=3, L rises to 3; v.stop=1 < 3 hits k=4; mark absorbs t (extra=2).
--    pushFeature .up [2,3] [[1,4]] = [[2,4]] (range [2,4]), while c.head = 4->3 has range [3,4]!
def d1FailNoGeo : List Int := [4, 1, 2, 3, 2, 1]

-- 7. Adversarial test C: Full segmentBreak gap-creation!
--    Real parsePens input! Previous up segment [0, 6, 2, 10] -> l = [2, 6] (from pen 6->2).
--    Boundary at vertex 3 = 10: f = 10->5 ([5, 10], overlaps [2, 6] at [5, 6] -> NO GAP!).
--    s = 5->9, t = 9->7 (absorbed! c.head = 10->7 = [7, 10]), u = 7->8, v = 8->4 (hits k=4!).
--    Now check hasFeatureGap l (elem c.head): l=[2,6], c.head=[7,10] -> 6 < 7 -> GAP CREATED!!
def gapCreateVerts : List ℚ := [0, 6, 2, 10, 5, 9, 7, 8, 4]

-- 8. Full E1 + adversarial trace evaluation
def runAudit : IO Unit := do
  IO.println "=== E1: Detailed verification of Lesson 79 five inputs ==="
  let expectedVerts : List (String × List ℚ) :=
    [("上图", [9,5,8,4,12,5,9,7,11,4,6,1]),
     ("下图", [11,3,6,2,10,3,7,5,9,6,8,1]),
     ("下图改", [11,3,6,2,10,3,7,5,9,4,8,1]),
     ("上图去并列甲", [9,5,8,4,12,6,9,7,11,3,6,1]),
     ("上图去并列乙", [18,10,16,8,24,11,18,14,22,9,12,2])]
  for (name, vs) in expectedVerts do
    let raw := FM33.Absorb.Eval.rawBars vs
    let ps := FM33.Absorb.Eval.pensOf vs
    let parsedVerts : List ℚ := match ps with
      | [] => []
      | p0 :: _ => p0.start.pivot.extreme :: ps.map (·.stop.pivot.extreme)
    let dirs := ps.map (fun p => if p.dir == .up then "U" else "D")
    let rows := FM33.Absorb.trace ps 0
    let summary := rows.map fun r => (r.seg.firstPen, r.endVertex, r.confirmIdx, 3 + r.seg.more.length)
    -- check noTie at vertex 3 (d = .down, f = ps[3], xs = ps.drop 4)
    let (ntFull, ntPref, fi3, ex3, mi3) := match ps.drop 3 with
      | f :: xs =>
        let tip := f.start.pivot.extreme
        let base := f.stop.pivot.extreme
        let ntF := xs.all fun (p : Pen ℚ) => decide (p.dir = Dir.down) || decide (p.start.pivot.extreme ≠ tip)
        let ntP := (xs.take 4).all fun (p : Pen ℚ) => decide (p.dir = Dir.down) || decide (p.start.pivot.extreme ≠ tip)
        let fi := fracIdx .down tip base 1 xs
        let (ex, mi) := match reduce .down f xs with
          | some c => (some c.extra, mainIdx .down c.head.start.pivot.extreme c.head.stop.pivot.extreme 1 (xs.drop c.extra))
          | none => (none, none)
        (ntF, ntP, fi, ex, mi)
      | [] => (false, false, none, none, none)
    -- check Pre079 vs FM33 observeBreakFractal at vertex 3
    let (obsFM, obs079) := match ps.drop 3 with
      | f :: xs =>
        let tip := f.start.pivot.extreme
        let base := f.stop.pivot.extreme
        (observeBreakFractal .down .noGap tip base 4 [elem f 3] [] false false xs,
         pre079ObserveBreakFractal .down .noGap tip base 4 [elem f 3] [] false false xs)
      | [] => (none, none)
    IO.println s!"[{name}] raw={raw.length} pens={ps.length} vertsMatch={parsedVerts == vs} dirs={dirs}"
    IO.println s!"  rows={repr summary} obs@3=(FM33:{showKind obsFM}, Pre079:{showKind obs079})"
    IO.println s!"  at v3: noTie(full xs)={ntFull} noTie(confirm prefix)={ntPref} fracIdx={repr fi3} reduce.extra={repr ex3} mainIdx={repr mi3}"
    for r in rows do
      let segPens : List (Pen ℚ) := r.seg.a :: r.seg.b :: r.seg.c :: r.seg.more
      let segPts := segPens.map fun p => (p.start.pivot.extreme, p.stop.pivot.extreme)
      IO.println s!"    row: firstPen={r.seg.firstPen} endVertex={r.endVertex} confirmIdx={repr r.confirmIdx} endedBy={showKind r.seg.endedBy} segPens={repr segPts}"

  IO.println "\n=== Adversarial Test A1: tieSwallowPrices [10,4,10,6,8,5] ==="
  match FM33.Eval.fromDir .down tieSwallowPrices with
  | f :: xs =>
    let tip := f.start.pivot.extreme; let base := f.stop.pivot.extreme
    let fi := fracIdx .up tip base 1 xs
    let rc := reduce .up f xs
    let obs := observeBreakFractal .up .noGap tip base 1 [elem f 0] [] false false xs
    match rc with
    | some c =>
      let mi := mainIdx .up c.head.start.pivot.extreme c.head.stop.pivot.extreme 1 (xs.drop c.extra)
      IO.println s!"  obs={showKind obs} fracIdx={repr fi} reduce.extra={c.extra} c.head=({c.head.start.pivot.extreme}->{c.head.stop.pivot.extreme}) (c.apply xs).len={(c.apply xs).length} mainIdx={repr mi}"
    | none => IO.println "  reduce = none"
  | [] => pure ()

  IO.println "\n=== Adversarial Test A2: tieA4FailPrices [10,4,10,6,8,5,9,7,8,4] ==="
  match FM33.Eval.fromDir .down tieA4FailPrices with
  | f :: xs =>
    let tip := f.start.pivot.extreme; let base := f.stop.pivot.extreme
    let fi := fracIdx .up tip base 1 xs
    match reduce .up f xs with
    | some c =>
      let mi := mainIdx .up c.head.start.pivot.extreme c.head.stop.pivot.extreme 1 (xs.drop c.extra)
      let r2 := reduce .up c.head (xs.drop c.extra)
      IO.println s!"  fracIdx={repr fi} r1.extra={c.extra} r1.head=({c.head.start.pivot.extreme}->{c.head.stop.pivot.extreme}) mainIdx={repr mi} r2.extra={repr (r2.map (·.extra))} r2.head={repr (r2.map fun x => (x.head.start.pivot.extreme, x.head.stop.pivot.extreme))}"
    | none => IO.println "  r1 = none"
  | [] => pure ()

  IO.println "\n=== Adversarial Test A3: trace swallowing confirming pen on full parsePens tied input ==="
  let tieTraceVerts : List ℚ := [0, 6, 2, 10, 4, 10, 6, 8, 5, 7, 3]
  let ttPs := FM33.Absorb.Eval.pensOf tieTraceVerts
  let ttVerts := match ttPs with | [] => [] | p0 :: _ => p0.start.pivot.extreme :: ttPs.map (·.stop.pivot.extreme)
  let ttRows := FM33.Absorb.trace ttPs 0
  IO.println s!"  vertsMatch={ttVerts == tieTraceVerts} pens={ttPs.length}"
  for r in ttRows do
    let segPens : List (Pen ℚ) := r.seg.a :: r.seg.b :: r.seg.c :: r.seg.more
    let segPts := segPens.map fun p => (p.start.pivot.extreme, p.stop.pivot.extreme)
    IO.println s!"    row: firstPen={r.seg.firstPen} endVertex={r.endVertex} confirmIdx={repr r.confirmIdx} endedBy={showKind r.seg.endedBy} segPens={repr segPts}"
  match FM33.Absorb.winner 0 0 ttPs with
  | some w =>
    IO.println s!"  winner@0: size={w.size} endVertex={w.row.endVertex} confirmIdx={repr w.row.confirmIdx} cut.extra={w.cut.extra} cut.head=({w.cut.head.start.pivot.extreme}->{w.cut.head.stop.pivot.extreme}) (confirmIdx==cut.extra: confirming pen 8->5 was SWALLOWED!)"
  | none => IO.println "  winner@0 = none"

  IO.println "\n=== Adversarial Test B: D1 fails without geometry on [4,1,2,3,2,1] ==="
  match FM33.Eval.fromDir .down d1FailNoGeo with
  | f :: xs =>
    let ch := decide ((f :: xs).IsChain (fun (a b : Pen Int) => a.stop.pivot = b.start.pivot))
    let hr := decide (f.dir ≠ Dir.up)
    let nt := xs.all (fun (p : Pen Int) => decide (p.dir = Dir.up) || decide (p.start.pivot.extreme ≠ f.start.pivot.extreme))
    let geo := (f :: xs).all (fun (p : Pen Int) => decide (p.dir = Dir.up) || fitsB Dir.up p)
    let fi := fracIdx .up f.start.pivot.extreme f.stop.pivot.extreme 1 xs
    match reduce .up f xs with
    | some c =>
      let mi := mainIdx .up c.head.start.pivot.extreme c.head.stop.pivot.extreme 1 (xs.drop c.extra)
      let pushed := pushPens .up 1 [elem f 0] (xs.take c.extra)
      IO.println s!"  ch={ch} hr={hr} nt={nt} geo={geo} fracIdx={repr fi} extra={c.extra} mainIdx={repr mi}"
      IO.println s!"  pushed.ranges={repr (pushed.map fun e => (e.range.lo, e.range.hi))} vs c.head.range=({c.head.range.lo}, {c.head.range.hi})"
    | none => IO.println "  reduce = none"
  | [] => pure ()

  IO.println "\n=== Adversarial Test C: Full segmentBreak gap-creation on [0,6,2,10,5,9,7,8,4] ==="
  let gPs := FM33.Absorb.Eval.pensOf gapCreateVerts
  let gVerts := match gPs with | [] => [] | p0 :: _ => p0.start.pivot.extreme :: gPs.map (·.stop.pivot.extreme)
  let before := gPs.take 3
  let after := gPs.drop 3
  match after with
  | f :: xs =>
    let nt := xs.all (fun (p : Pen ℚ) => decide (p.dir = Dir.up) || decide (p.start.pivot.extreme ≠ f.start.pivot.extreme))
    let bp := breakPure .up before after
    let sbOrig := segmentBreak .main .up before after
    match reduce .up f xs with
    | some c =>
      let redAfter := c.apply xs
      let sbRed := segmentBreak .main .up before redAfter
      let obsOrig := observeBreakFractal .up .noGap f.start.pivot.extreme f.stop.pivot.extreme 4 [elem f 3] [] false false xs
      let obsRed := observeBreak .up .noGap c.head.start.pivot.extreme c.head.stop.pivot.extreme 4 [elem c.head 3] [] false false (xs.drop c.extra)
      let lastFeat := (stdFeatureSeq .up (featureSeq .up before)).getLast?
      let gapOrig := lastFeat.map (fun l => decide (hasFeatureGap l (elem f 3)))
      let gapRed := lastFeat.map (fun l => decide (hasFeatureGap l (elem c.head 3)))
      IO.println s!"  vertsMatch={gVerts == gapCreateVerts} noTie={nt} extra={c.extra} c.head=({c.head.start.pivot.extreme}->{c.head.stop.pivot.extreme})"
      IO.println s!"  observer(.noGap): FM33.observeBreakFractal={showKind obsOrig}, prod observeBreak(reduced)={showKind obsRed}"
      IO.println s!"  full segmentBreak: breakPure(orig)={showKind bp}, segmentBreak.main(orig)={showKind sbOrig}, segmentBreak.main(reduced)={showKind sbRed}"
      IO.println s!"  hasFeatureGap with l={repr (lastFeat.map fun l => (l.range.lo, l.range.hi))}: orig={repr gapOrig}, reduced={repr gapRed}"
    | none => IO.println "  reduce = none"
  | [] => pure ()

#eval runAudit

end AuditAB
