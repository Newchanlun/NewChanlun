import Chan.Defs.Base.Instance
import Chan.Proofs.SegLandPipeline
import Mathlib.Data.Rat.Init

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path

def fmtKind : Option SegTermKind → String
  | none => "none"
  | some .noGap => "noGap"
  | some .secondFractal => "secFrac"

def fmtDir : Dir → String
  | .up => "up"
  | .down => "down"

def fmtTie : PenTiePolicy → String
  | .preferEarlier => "early"
  | .preferLater => "late"

def mkPt {P : Type*} [LinearOrder P] (x : P) : Bar P := ⟨x, x, le_rfl⟩

def interpInt (steps : Nat) (a b : Int) : List (Bar Int) :=
  (List.range steps).map fun k => mkPt (a * (steps : Int) + (b - a) * (k : Int))

def polyInt (steps : Nat) : List Int → List (Bar Int)
  | [] => []
  | [v] => [mkPt (v * (steps : Int))]
  | a :: b :: rest => interpInt steps a b ++ polyInt steps (b :: rest)

def barsOfVerts (steps : Nat) (vs : List Int) : List (Bar Int) :=
  match vs with
  | a :: b :: _ =>
    let last2 := vs.reverse
    match last2 with
    | z :: y :: _ =>
      let w0 := a * (steps : Int) + (if a < b then 1 else -1)
      let w1 := z * (steps : Int) + (if y < z then -1 else 1)
      [mkPt w0] ++ polyInt steps vs ++ [mkPt w1]
    | _ => []
  | _ => []

def fmtCuts (ss : List (Segment Int)) : String :=
  let parts := ss.map fun s => s!"({s.firstPen},{s.firstPen + 3 + s.more.length},{fmtKind s.endedBy})"
  "[" ++ String.intercalate ", " parts ++ "]"

-- 1. Check Item 4a: period-6 wave [0, 1, 0, 2, 1, 2, 0] repeated 4 times
def pat4a : List Int := [0, 1, 0, 2, 1, 2]
def verts4a (reps : Nat) : List Int :=
  (List.replicate reps pat4a).flatten ++ [0]

#eval do
  let ps := parsePens oldPenRule (klineNormalize ⟨.up⟩ (barsOfVerts 5 (verts4a 4)))
  IO.println s!"4a pens.length = {ps.length}"
  IO.println s!"4a start=0: {fmtCuts (segmentTrace .main ps 0)}"
  IO.println s!"4a start=6: {fmtCuts (segmentTrace .main ps 6)}"

-- 2. Check Item 4b & 6: v79_ext2
def verts4b : List Int := [9, 5, 8, 4, 12, 5, 9, 7, 11, 4, 6, 1, 5, 2, 7, 3, 8]

#eval do
  let ps := parsePens oldPenRule (klineNormalize ⟨.up⟩ (barsOfVerts 5 verts4b))
  let ss : List (Segment Int) := segmentTrace .main ps 0
  IO.println s!"4b pens.length = {ps.length}"
  IO.println s!"4b cuts: {fmtCuts ss}"
  IO.println s!"4b stds: {repr (ss.map standardizeSegment)}"
  let info := ss.map fun (s : Segment Int) =>
    s!"({fmtDir s.a.dir},{fmtKind s.endedBy},en={s.toSeg.entry},ex={s.toSeg.exit},[{s.toSeg.range.lo},{s.toSeg.range.hi}])"
  IO.println s!"4b info: {info}"

-- 3. Check Item 7: Confirmed segment erasure after arbitrary delay
def erasePrefixVerts (N : Nat) : List Int :=
  [1, 4, 2, 5, 3, 4, 2] ++ (List.replicate N [4, 2]).flatten

def erasePrefBars (N : Nat) : List (Bar Int) :=
  [mkPt 11] ++ polyInt 10 (erasePrefixVerts N) ++ [mkPt 21]

def eraseFullBars (N : Nat) : List (Bar Int) :=
  [mkPt 11] ++ polyInt 10 (erasePrefixVerts N) ++ [mkPt 21, mkPt 60, mkPt 0, mkPt 10]

#eval do
  for N in [0, 1, 2, 3] do
    let pref := erasePrefBars N
    let full := eraseFullBars N
    for (rname, r) in [("old", oldPenRule), ("new", newPenRule), ("six", sixBarPenRule), ("disj", disjointFractalPenRule oldPenRule)] do
      for tie in [PenTiePolicy.preferEarlier, PenTiePolicy.preferLater] do
        for pol in [InitIncludePolicy.mk .up, InitIncludePolicy.mk .down] do
          let pPref := parsePens r (klineNormalize pol pref) tie
          let pFull := parsePens r (klineNormalize pol full) tie
          let sPref : List (Segment Int) := segmentTrace .main pPref 0
          let sFull : List (Segment Int) := segmentTrace .main pFull 0
          let confPref := (sPref.filter fun (s : Segment Int) => s.endedBy.isSome).length
          if confPref == 0 || !pFull.isEmpty || !sFull.isEmpty then
            IO.println s!"FAIL N={N} {rname} {fmtTie tie}: pPref={pPref.length} confPref={confPref} pFull={pFull.length} sFull={sFull.length}"
    let p0 := parsePens oldPenRule (klineNormalize ⟨.up⟩ pref)
    let p1 := parsePens oldPenRule (klineNormalize ⟨.up⟩ full)
    IO.println s!"Item 7 check N={N}: prefLen={pref.length} fullLen={full.length} pPref(old)={p0.length} sPref(old)={fmtCuts (segmentTrace .main p0 0)} pFull(old)={p1.length}"

-- 4. Check Item 3: Rational dense-order pending case-2 chain in [0, 1] ⊂ ℚ
def ratPt (x : Rat) (i : Nat) : MergedBar Rat :=
  MergedBar.singleton ⟨x, x, le_rfl⟩ i

def ratVertex (d : Dir) (x : Rat) (i : Nat) : LocalFractal Rat :=
  match d with
  | .up => ⟨i, ratPt (x + 1) i, ratPt x (i + 1), ratPt (x + 1) (i + 2), .bottom, by
      have h1 : x < x + 1 := lt_add_one x
      have h2 : ¬ (x + 1 < x) := not_lt_of_gt h1
      simp [ratPt, MergedBar.singleton, classifyTriple, Bar.strictUp, Bar.strictDown, h1, h2]⟩
  | .down => ⟨i, ratPt (x - 1) i, ratPt x (i + 1), ratPt (x - 1) (i + 2), .top, by
      have h1 : x - 1 < x := sub_one_lt x
      have h2 : ¬ (x < x - 1) := not_lt_of_gt h1
      simp [ratPt, MergedBar.singleton, classifyTriple, Bar.strictUp, Bar.strictDown, h1, h2]⟩

def ratVertices (d : Dir) (i : Nat) : List Rat → List (LocalFractal Rat)
  | [] => []
  | x :: xs => ratVertex d x i :: ratVertices d.flip (i + 4) xs

def ratPens (vs : List Rat) : List (Pen Rat) :=
  match ratVertices .up 0 vs with
  | [] => []
  | a :: as => connectPivots ⟨a, none, by simp⟩ as

def pow2Rat : Nat → Rat
  | 0 => 1
  | n + 1 => pow2Rat n / 2

def ratCase2Verts (N : Nat) : List Rat :=
  let tail := (List.range N).flatMap fun k =>
    [1 / 2 + pow2Rat (k + 1), 1 / 2 + pow2Rat (k + 3)]
  [0, 1 / 4, 0, 1, 3 / 4] ++ tail

#eval do
  for N in [1, 2, 3, 4, 5] do
    let ps := ratPens (ratCase2Verts N)
    let before := ps.take 3
    let after := ps.drop 3
    let brkMain := segmentBreak .main .up before after
    let brkExt := segmentBreak ⟨.thirdPenBreaksFirst, .extremeVertex⟩ .up before after
    let secondStack := after.tail.foldl (fun (st : List (FeatureElem Rat)) (p : Pen Rat) =>
      if p.dir == Dir.up then pushFeature Dir.down ⟨p.range, ⟨0, 0, le_rfl⟩⟩ st else st) []
    IO.println s!"Item 3 Rat N={N}: pens={ps.length} brkMain={fmtKind brkMain} brkExt={fmtKind brkExt} secondStackLen={secondStack.length}"
