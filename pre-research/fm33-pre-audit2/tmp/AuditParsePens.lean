import ChanExplore.ParsePens
import Chan.Defs.Base.Instance
import Mathlib.Algebra.Order.Ring.Rat

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order FM33

#print axioms FM33.penPivots_chain
#print axioms FM33.parsePens_T2_preconditions
#print axioms FM33.parsePens_T2
#print axioms FM33.parsePens_follows
#print axioms FM33.parsePens_T1

namespace AuditPP

def showDir : Dir → String | .up => "up" | .down => "down"
def showKind : Option SegTermKind → String
  | none => "none"
  | some .noGap => "some .noGap"
  | some .secondFractal => "some .secondFractal"

def pt (q : ℚ) : Bar ℚ := ⟨q, q, le_rfl⟩

def rawBars (vertices : List ℚ) : List (Bar ℚ) :=
  let edges := vertices.zip vertices.tail
  match edges.head?, edges.getLast? with
  | some (a,b), some (y,z) =>
    [pt ((a+b)/2)] ++
    edges.flatMap (fun (u,v) => [pt u, pt ((3*u+v)/4), pt ((u+v)/2), pt ((u+3*v)/4)]) ++
    [pt z, pt ((y+z)/2)]
  | _, _ => []

def rules : List (String × PenRule) :=
  [("old", oldPenRule),
   ("new", newPenRule),
   ("sixBar", sixBarPenRule),
   ("disjointNew", disjointFractalPenRule newPenRule),
   ("custom(2,1,false)", ⟨2, 1, false⟩)]

def policies : List (String × PenTiePolicy) :=
  [("preferEarlier", .preferEarlier), ("preferLater", .preferLater)]

def shangtu : List ℚ := [9,5,8,4,12,5,9,7,11,4,6,1]

def mb (lo hi : Int) (i : Nat) (h : lo ≤ hi := by omega) : MergedBar Int :=
  ⟨⟨lo, hi, h⟩, ⟨i, i, Nat.le_refl _⟩, i, i⟩

def nonFreeBars : List (MergedBar Int) :=
  [ mb 4 4 0, mb 1 1 1, mb 4 7 2, mb 5 6 3, mb 4 7 4,
    mb 8 8 5, mb 10 10 6, mb 7 7 7,
    mb 5 5 8, mb 4 4 9, mb 3 3 10, mb 2 2 11, mb 5 5 12,
    mb 6 6 13, mb 7 7 14, mb 7 7 15, mb 8 8 16, mb 6 6 17,
    mb 5 5 18, mb 5 5 19, mb 5 5 20, mb 4 4 21, mb 6 6 22,
    mb 7 7 23, mb 8 8 24, mb 8 8 25, mb 9 9 26, mb 6 6 27,
    mb 4 4 28, mb 3 3 29, mb 2 2 30, mb 1 1 31, mb 4 4 32 ]

def hasAnyInclusion (xs : List (MergedBar Int)) : Bool :=
  (xs.zip xs.tail).any fun (a, b) => decide (hasInclusion a.range b.range)

theorem nonFree_not_inclusion_free : ¬ IsInclusionFree nonFreeBars := by
  intro h
  have h2 : decide (IsInclusionFree nonFreeBars) = false := by decide
  exact absurd (decide_eq_true h) (by simp [h2])

theorem nonFree_pens_len : (parsePens oldPenRule nonFreeBars .preferEarlier).length = 6 := by decide

-- Concrete application of P1, P2, P4 on nonFreeBars (not inclusion-free, not from klineNormalize!)
example : (penPivots oldPenRule nonFreeBars .preferEarlier).IsChain (ValidPenPair oldPenRule nonFreeBars) :=
  penPivots_chain oldPenRule nonFreeBars .preferEarlier

example : (parsePens oldPenRule nonFreeBars .preferEarlier).IsChain links ∧
    ∀ d : Dir, geometry d (parsePens oldPenRule nonFreeBars .preferEarlier) :=
  parsePens_T2_preconditions oldPenRule nonFreeBars .preferEarlier

example : (parsePens oldPenRule nonFreeBars .preferEarlier).IsChain follows :=
  parsePens_follows oldPenRule nonFreeBars .preferEarlier

-- Concrete non-trivial instantiation of P3 and P5 via the actual theorems parsePens_T2 and parsePens_T1!
theorem nonFree_T1_T2_nontrivial :
    (match (parsePens oldPenRule nonFreeBars .preferEarlier).drop 1 with
    | f :: xs =>
      decide (f.dir ≠ Dir.up) &&
      (observeBreak .up .noGap f.start.pivot.extreme f.stop.pivot.extreme 2 [elem f 1] [] false false xs == some .noGap) &&
      (scanMain .up f.start.pivot.extreme f.stop.pivot.extreme xs == some .noGap) &&
      (observeBreakFractal .up .noGap f.start.pivot.extreme f.stop.pivot.extreme 2 [elem f 1] [] false false xs == some .noGap) &&
      (scanFractal .up f.start.pivot.extreme f.stop.pivot.extreme xs == some .noGap)
    | [] => false) = true := by
  decide

def fitsB {P : Type _} [LinearOrder P] (d : Dir) (q : Pen P) : Bool :=
  decide (near d q.range = q.start.pivot.extreme ∧ far d q.range = q.stop.pivot.extreme)

def runChecks : IO Unit := do
  let norm := klineNormalize ⟨.up⟩ (rawBars shangtu)
  IO.println s!"[shangtu] raw={(rawBars shangtu).length} norm={norm.length}"
  for (rn, r) in rules do
    for (pn, p) in policies do
      let pivs := penPivots r norm p
      let ps := parsePens r norm p
      let validChain := decide (pivs.IsChain (ValidPenPair r norm))
      let linksChain := decide (ps.IsChain (fun a b => a.stop.pivot = b.start.pivot))
      let followsChain := decide (ps.IsChain (fun a b => a.dir ≠ b.dir ∧ a.stop.pivot = b.start.pivot))
      let geoUp := ps.all fun q => decide (q.dir = .up) || fitsB .up q
      let geoDown := ps.all fun q => decide (q.dir = .down) || fitsB .down q
      let sl := ps.drop 3
      let (t1ok, t2ok, v1, v2) := match sl with
        | f :: xs =>
          let d := f.dir.flip
          let o1 := observeBreak d .noGap f.start.pivot.extreme f.stop.pivot.extreme 4 [elem f 3] [] false false xs
          let s1 := scanMain d f.start.pivot.extreme f.stop.pivot.extreme xs
          let o2 := observeBreakFractal d .noGap f.start.pivot.extreme f.stop.pivot.extreme 4 [elem f 3] [] false false xs
          let s2 := scanFractal d f.start.pivot.extreme f.stop.pivot.extreme xs
          (o1 == s1, o2 == s2, showKind o1, showKind o2)
        | [] => (true, true, "empty", "empty")
      IO.println s!"  rule={rn} tie={pn} pivs={pivs.length} pens={ps.length} valid={validChain} links={linksChain} follows={followsChain} geo=({geoUp},{geoDown}) T1ok={t1ok}({v1}) T2ok={t2ok}({v2})"
  let nfFree := decide (IsInclusionFree nonFreeBars)
  let nfPs := parsePens oldPenRule nonFreeBars .preferEarlier
  let nfExtremes := nfPs.map fun p => (showDir p.dir, p.start.pivot.extreme, p.stop.pivot.extreme)
  IO.println s!"[nonFreeBars] IsInclusionFree={nfFree} hasAnyInclusion={hasAnyInclusion nonFreeBars} pens={nfPs.length} data={repr nfExtremes}"
  match nfPs.drop 1 with
  | f :: xs =>
    let d := f.dir.flip
    let o1 := observeBreak d .noGap f.start.pivot.extreme f.stop.pivot.extreme 2 [elem f 1] [] false false xs
    let s1 := scanMain d f.start.pivot.extreme f.stop.pivot.extreme xs
    let o2 := observeBreakFractal d .noGap f.start.pivot.extreme f.stop.pivot.extreme 2 [elem f 1] [] false false xs
    let s2 := scanFractal d f.start.pivot.extreme f.stop.pivot.extreme xs
    IO.println s!"  [nonFreeBars slice@1 d={showDir d}] f=({f.start.pivot.extreme}->{f.stop.pivot.extreme}) T1: obs={showKind o1} scan={showKind s1} | T2: obs={showKind o2} scan={showKind s2}"
  | [] => IO.println "  [nonFreeBars slice@1] empty!"
  -- Tie policy difference example (#2321 F4 style: two equal tops at 1 and 5 where earlier vs later differs)
  let tieBars : List (MergedBar Int) :=
    [ mb 0 0 0, mb 5 5 1, mb 2 2 2, mb 1 1 3, mb 2 2 4, mb 5 5 5, mb 2 2 6, mb 1 1 7, mb 0 0 8, mb 2 2 9 ]
  let te := parsePens oldPenRule tieBars .preferEarlier
  let tl := parsePens oldPenRule tieBars .preferLater
  IO.println s!"[tieBars] earlier={te.length} ({repr (te.map fun p => (p.start.pivot.first, p.stop.pivot.first))}) later={tl.length} ({repr (tl.map fun p => (p.start.pivot.first, p.stop.pivot.first))})"

#eval runChecks

end AuditPP
