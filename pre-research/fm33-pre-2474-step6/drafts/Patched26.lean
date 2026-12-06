import Mathlib.Algebra.Order.Ring.Rat
import Chan.Defs.Base.Instance

namespace Step6.Patched26

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order

def rawBarsRat (vertices : List ℚ) : List (Bar ℚ) :=
  let edges := vertices.zip vertices.tail
  match edges.head?, edges.getLast? with
  | some (a, b), some (y, z) =>
    let pt (q : ℚ) : Bar ℚ := ⟨q, q, le_rfl⟩
    [pt ((a + b) / 2)] ++
    edges.flatMap (fun (u, v) =>
      [pt u, pt ((3 * u + v) / 4), pt ((u + v) / 2), pt ((u + 3 * v) / 4)]) ++
    [pt z, pt ((y + z) / 2)]
  | _, _ => []

def pensOfRat (vertices : List ℚ) : List (Pen ℚ) :=
  parsePens oldPenRule (klineNormalize ⟨.up⟩ (rawBarsRat vertices))

def toRatList (xs : List Int) : List ℚ := xs.map fun x => (x : ℚ)

def v79_upper      : List Int := [9, 5, 8, 4, 12, 5, 9, 7, 11, 4, 6, 1]
def v79_lower      : List Int := [11, 3, 6, 2, 10, 3, 7, 5, 9, 6, 8, 1]
def v79_lower_mod  : List Int := [11, 3, 6, 2, 10, 3, 7, 5, 9, 4, 8, 1]
def v79_upper_nt1  : List Int := [9, 5, 8, 4, 12, 6, 9, 7, 11, 3, 6, 1]
def v79_upper_nt2  : List Int := [18, 10, 16, 8, 24, 11, 18, 14, 22, 9, 12, 2]

def v81_1a : List Int := [0, 3, 1, 9, 6, 8, 5, 8, 6, 10]
def v81_1b : List Int := [0, 3, 1, 9, 6, 8, 5, 8, 6, 9]
def v81_1c : List Int := [0, 3, 1, 10, 6, 8, 5, 8, 6, 9]
def v81_1d : List Int := [0, 3, 1, 9, 6, 7, 5, 8, 6, 10]
def v81_1e : List Int := [0, 3, 1, 9, 6, 7, 5, 8, 6, 9]
def v81_1f : List Int := [0, 3, 1, 10, 6, 7, 5, 8, 6, 9]
def v81_1g : List Int := [0, 3, 1, 9, 6, 8, 5, 7, 6, 10]
def v81_1h : List Int := [0, 3, 1, 9, 6, 8, 5, 7, 6, 9]
def v81_1i : List Int := [0, 3, 1, 10, 6, 8, 5, 7, 6, 9]

def v81_2a : List Int := [0, 3, 1, 8, 5, 7, 3, 7, 5, 9]
def v81_2b : List Int := [0, 3, 1, 8, 5, 7, 3, 7, 5, 8]
def v81_2c : List Int := [0, 3, 1, 9, 5, 7, 3, 7, 5, 8]
def v81_2d : List Int := [0, 3, 1, 8, 5, 6, 3, 7, 5, 9]
def v81_2e : List Int := [0, 3, 1, 8, 5, 6, 3, 7, 5, 8]
def v81_2f : List Int := [0, 3, 1, 9, 5, 6, 3, 7, 5, 8]
def v81_2g : List Int := [0, 3, 1, 8, 5, 7, 3, 6, 5, 9]
def v81_2h : List Int := [0, 3, 1, 8, 5, 7, 3, 6, 5, 8]
def v81_2i : List Int := [0, 3, 1, 9, 5, 7, 3, 6, 5, 8]

def v78_52      : List Int := [0, 2, 1, 7, 5, 6, 3, 7, 5, 8]
def v67_28_up   : List Int := [2, 7, 5, 9, 6, 8, 1]
def v67_28_down : List Int := [8, 3, 5, 1, 4, 2, 9]

abbrev SegRow := Nat × Nat × Option SegTermKind

def allCases : List (String × Dir × List Int × List SegRow) :=
  [("79-上图",         .down, v79_upper,     [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]),
   ("79-下图",         .down, v79_lower,     [(0, 3, some .noGap), (3, 10, none)]),
   ("79-下图改",       .down, v79_lower_mod, [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]),
   ("79-上图去并列甲", .down, v79_upper_nt1, [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]),
   ("79-上图去并列乙", .down, v79_upper_nt2, [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]),
   ("81-1a",           .up,   v81_1a,        [(0, 9, none)]),
   ("81-1b",           .up,   v81_1b,        [(0, 9, none)]),
   ("81-1c",           .up,   v81_1c,        [(0, 9, none)]),
   ("81-1d",           .up,   v81_1d,        [(0, 9, none)]),
   ("81-1e",           .up,   v81_1e,        [(0, 9, none)]),
   ("81-1f",           .up,   v81_1f,        [(0, 9, none)]),
   ("81-1g",           .up,   v81_1g,        [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]),
   ("81-1h",           .up,   v81_1h,        [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]),
   ("81-1i",           .up,   v81_1i,        [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]),
   ("81-2a",           .up,   v81_2a,        [(0, 9, none)]),
   ("81-2b",           .up,   v81_2b,        [(0, 9, none)]),
   ("81-2c",           .up,   v81_2c,        [(0, 9, none)]),
   ("81-2d",           .up,   v81_2d,        [(0, 9, none)]),
   ("81-2e",           .up,   v81_2e,        [(0, 9, none)]),
   ("81-2f",           .up,   v81_2f,        [(0, 9, none)]),
   ("81-2g",           .up,   v81_2g,        [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]),
   ("81-2h",           .up,   v81_2h,        [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]),
   ("81-2i",           .up,   v81_2i,        [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]),
   ("078:52",          .up,   v78_52,        [(0, 9, none)]),
   ("067:28-上",       .up,   v67_28_up,     [(0, 3, some .noGap), (3, 6, none)]),
   ("067:28-下",       .down, v67_28_down,   [(0, 3, some .noGap), (3, 6, none)])]

def cuts (ps : List (Pen ℚ)) : List SegRow :=
  (segmentTrace .main ps 0).map fun s => (s.firstPen, s.firstPen + 3 + s.more.length, s.endedBy)

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

theorem patchedTable26 :
    allCases.length = 26 ∧
    (allCases.all fun (_, _, vs, expected) => cuts (pensOfRat (toRatList vs)) == expected) = true := by
  decide +kernel

theorem patchedLesson79Highs :
    ((segmentTrace .main (pensOfRat (toRatList v79_upper)) 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (4, 12)) ∧
    ((parseSegments .main (pensOfRat (toRatList v79_upper)) 0).items[1]?.map (fun s => (s.range.lo, s.range.hi)) = some (4, 12)) ∧
    ((segmentTrace .main (pensOfRat (toRatList v79_lower)) 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (2, 10)) ∧
    ((parseSegments .main (pensOfRat (toRatList v79_lower)) 0).items[1]?.map (fun s => (s.range.lo, s.range.hi)) = some (2, 10)) ∧
    ((segmentTrace .main (pensOfRat (toRatList v79_upper_nt1)) 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (4, 12)) ∧
    ((segmentTrace .main (pensOfRat (toRatList v79_upper_nt2)) 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (8, 24)) ∧
    ((parseSegments .main (pensOfRat (toRatList v79_upper_nt2)) 0).items[1]?.map (fun s => (s.range.lo, s.range.hi)) = some (8, 24)) := by
  repeat (first | apply And.intro | decide +kernel)

set_option pp.universes true
#check @observeBreak
#check @observeBreakMain
#check @segmentBreak
#check @splicePen?
#check @markFirstAbsorb
#check @editConfirmOnce
#check @atTimeMain
#check @nextSegment
#check @segmentTrace
#check @segmentTrace.walk
#check @segmentTrace.walkMain
#check @parseSegments
#check @segmentBase

#print axioms patchedTable26
#print axioms patchedLesson79Highs

end Step6.Patched26
