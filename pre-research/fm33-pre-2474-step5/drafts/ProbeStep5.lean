import ChanExplore.ComboGate
import ChanExplore.ComboVariants
import ChanExplore.Candidates2474
import ChanExplore.Closed
import ChanTest.Table2474Fields
import ChanTest.Step4Table26
import ChanTest.ClosedFixtures

namespace Step5Probe

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open FM33 (elem far)
open FM33.Absorb (Cut Row Win sizes cutAt openRow splice? confirmedRows)
open FM33.Absorb.B (sweep edit reduceB shift rowAt)
open FM33.Combo (observeBreakFractal81 breakPure81)
open FM33.Combo.Variants (traceBWith sweep1 edit1 reduceB1 traceD3)
open FM33.ComboGate (traceGateNext)
open FM33.Table2474
open FM33.Table2474.Fields
open FM33.Table2474.Lesson79 FM33.Table2474.Lesson81Fig1 FM33.Table2474.Lesson81Fig2 FM33.Table2474.Core
open FM33.Step4.Table26 (scoreR2_drawn4 scoreR2_textMod5 scoreR2_rest17)
open FM33.Step4 (RawSegValid rawSlice)

variable {P : Type _} [LinearOrder P]

-- ============ V2: 恢复项 2（第一种情况要求破原始 base，其余同 D3）============
def observeV2 (d : Dir) (kind : SegTermKind) (tip base : P) (i : Nat)
    (sameSide second : List (FeatureElem P)) (firstTurn secondTurn : Bool) :
    List (Pen P) → Option SegTermKind
  | [] => none
  | p :: ps =>
    let price := p.stop.pivot.extreme
    let e : FeatureElem P := ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩
    if kind = .noGap && advances d tip price then none
    else
      let u := if p.dir ≠ d then pushFeature d e sameSide else sameSide
      let v := if p.dir = d then pushFeature d.flip e second else second
      let turned := firstTurn || (match u.reverse with
        | m :: r :: _ => if d = .up then m.range.strictDown r.range else m.range.strictUp r.range
        | _ => false)
      let counter := secondTurn || recentFeatureTurn d.flip v
      match kind with
      | .noGap =>
        if p.dir ≠ d && advances d.flip base price && turned then some .noGap
        else observeV2 d kind tip base (i + 1) u v turned counter ps
      | .secondFractal =>
        if turned && counter then some .secondFractal
        else if advances d tip price then none
        else observeV2 d kind tip base (i + 1) u v turned counter ps

def breakV2 (d : Dir) (before after : List (Pen P)) : Option SegTermKind :=
  match (stdFeatureSeq d (featureSeq d before)).getLast?, after with
  | some l, f :: s :: t :: rest =>
    if f.dir = d || s.dir ≠ d || t.dir = d || !decide (overlapsList f.range [s.range, t.range])
      then none
    else
      let tip := f.start.pivot.extreme
      if !advances d (if d = .up then l.range.hi else l.range.lo) tip then none
      else
        let m := elem f before.length
        let mode := if hasFeatureGap l m then SegTermKind.secondFractal else SegTermKind.noGap
        observeV2 d mode tip f.stop.pivot.extreme (before.length + 1) [m] [] false false (s :: t :: rest)
  | _, _ => none

def traceV2 (pens : List (Pen P)) (start : Nat) : List (Row P) :=
  traceBWith breakV2 reduceB1 pens start

-- ============ V4: 恢复项 4（第二种情况先查新极值再认分型，其余同 D3）============
def traceV4 (pens : List (Pen P)) (start : Nat) : List (Row P) :=
  traceBWith FM33.Absorb.breakPure reduceB1 pens start

-- ============ V10: 恢复项 10（去掉首笔并入，保留 sweep1 与其余同 D3）============
def atTimeNoFirst (i carry : Nat) (ps : List (Pen P)) : Option (Win P) := do
  let a ← ps.head?
  (sizes ps.length).findSome? fun n => do
    let chunk := ps.take n
    let after := ps.drop n
    let r ← breakPure81 a.dir chunk after
    let s ← segmentOfPens i (some r) chunk
    let f ← after.head?
    let k := after.length - 1
    return ⟨⟨s, i + carry + n, some k⟩, n, ⟨f, 0⟩⟩

def walkV10 (pos : Nat → Nat) (ps : List (Pen P)) : Nat → List (Row P)
  | 0 => []
  | fuel + 1 =>
    match ps.inits.findSome? (atTimeNoFirst 0 0) with
    | none => (openRow 0 0 ps).toList.map (rowAt pos)
    | some w =>
      let k := w.row.confirmIdx.getD 0
      let (qs, h) := reduceB1 w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))
      rowAt pos w.row :: walkV10 (shift pos w.size 0 k h) qs fuel

def traceV10 (pens : List (Pen P)) (start : Nat) : List (Row P) :=
  let ps := pens.drop start
  walkV10 (start + ·) ps ps.length

-- ============ V12a: 恢复项 12a（允许起价与转折点并列且破当前合并中心远端 L，其余同 D3）============
def observeTieL (d : Dir) (kind : SegTermKind) (tip base : P) (i : Nat)
    (sameSide second : List (FeatureElem P)) (firstTurn secondTurn : Bool) :
    List (Pen P) → Option SegTermKind
  | [] => none
  | p :: ps =>
    let price := p.stop.pivot.extreme
    let e : FeatureElem P := ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩
    if kind = .noGap && advances d tip price then none
    else
      let curFar := match sameSide with
        | m :: _ => far d m.range
        | [] => base
      let u := if p.dir ≠ d then pushFeature d e sameSide else sameSide
      let v := if p.dir = d then pushFeature d.flip e second else second
      let turned := firstTurn || (match u.reverse with
        | m :: r :: _ => if d = .up then m.range.strictDown r.range else m.range.strictUp r.range
        | _ => false)
      let counter := secondTurn || recentFeatureTurn d.flip v
      match kind with
      | .noGap =>
        if p.dir ≠ d && (turned || (p.start.pivot.extreme = tip && advances d.flip curFar price))
        then some .noGap
        else observeTieL d kind tip base (i + 1) u v turned counter ps
      | .secondFractal =>
        if turned && counter then some .secondFractal
        else if advances d tip price then none
        else observeTieL d kind tip base (i + 1) u v turned counter ps

def breakTieL (d : Dir) (before after : List (Pen P)) : Option SegTermKind :=
  match (stdFeatureSeq d (featureSeq d before)).getLast?, after with
  | some l, f :: s :: t :: rest =>
    if f.dir = d || s.dir ≠ d || t.dir = d || !decide (overlapsList f.range [s.range, t.range])
      then none
    else
      let tip := f.start.pivot.extreme
      if !advances d (if d = .up then l.range.hi else l.range.lo) tip then none
      else
        let m := elem f before.length
        let mode := if hasFeatureGap l m then SegTermKind.secondFractal else SegTermKind.noGap
        observeTieL d mode tip f.stop.pivot.extreme (before.length + 1) [m] [] false false (s :: t :: rest)
  | _, _ => none

def markTieL (d : Dir) (L : P) (i last : Nat) : List (Pen P) → Nat
  | [] => last
  | p :: ps =>
    if p.dir ≠ d then
      if advances d.flip L p.stop.pivot.extreme then last
      else if advances d L p.stop.pivot.extreme ∨ p.stop.pivot.extreme = L then
        markTieL d p.stop.pivot.extreme (i + 1) i ps
      else markTieL d L (i + 1) last ps
    else markTieL d L (i + 1) last ps

def cutAtTieL (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat) : Option (Cut P) := do
  let j := markTieL d f.stop.pivot.extreme 1 0 (xs.take k)
  if j = 0 then return ⟨f, 0⟩
  let p ← (f :: xs)[j]?
  let g ← splice? f p
  return ⟨g, j⟩

def atTimeTieL (i carry : Nat) (ps : List (Pen P)) : Option (Win P) := do
  let a ← ps.head?
  (sizes ps.length).findSome? fun n => do
    let chunk := ps.take n
    let after := ps.drop n
    let r ← breakTieL a.dir chunk after
    let s ← segmentOfPens i (some r) chunk
    let f ← after.head?
    let k := after.length - 1
    let c ← if r = .noGap then cutAtTieL a.dir f after.tail k else some ⟨f, 0⟩
    return ⟨⟨s, i + carry + n, some k⟩, n, c⟩

def walkTieL (red : Cut P → Option SegTermKind → Nat → List (Pen P) → List (Pen P) × Nat)
    (pos : Nat → Nat) (ps : List (Pen P)) : Nat → List (Row P)
  | 0 => []
  | fuel + 1 =>
    match ps.inits.findSome? (atTimeTieL 0 0) with
    | none => (openRow 0 0 ps).toList.map (rowAt pos)
    | some w =>
      let k := w.row.confirmIdx.getD 0
      let (qs, h) := red w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))
      rowAt pos w.row :: walkTieL red (shift pos w.size w.cut.extra (k - w.cut.extra) h) qs fuel

def traceV12a (pens : List (Pen P)) (start : Nat) : List (Row P) :=
  let ps := pens.drop start
  walkTieL reduceB1 (start + ·) ps ps.length

def traceV12aSweep (pens : List (Pen P)) (start : Nat) : List (Row P) :=
  let ps := pens.drop start
  walkTieL reduceB (start + ·) ps ps.length

-- ============ V12b: 恢复项 12b（只恢复主干字面：起价并列且破原始 base 才确认，其余同 D3）============
def observeTieBase (d : Dir) (kind : SegTermKind) (tip base : P) (i : Nat)
    (sameSide second : List (FeatureElem P)) (firstTurn secondTurn : Bool) :
    List (Pen P) → Option SegTermKind
  | [] => none
  | p :: ps =>
    let price := p.stop.pivot.extreme
    let e : FeatureElem P := ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩
    if kind = .noGap && advances d tip price then none
    else
      let u := if p.dir ≠ d then pushFeature d e sameSide else sameSide
      let v := if p.dir = d then pushFeature d.flip e second else second
      let turned := firstTurn || (match u.reverse with
        | m :: r :: _ => if d = .up then m.range.strictDown r.range else m.range.strictUp r.range
        | _ => false)
      let counter := secondTurn || recentFeatureTurn d.flip v
      match kind with
      | .noGap =>
        if p.dir ≠ d && (turned || (p.start.pivot.extreme = tip && advances d.flip base price))
        then some .noGap
        else observeTieBase d kind tip base (i + 1) u v turned counter ps
      | .secondFractal =>
        if turned && counter then some .secondFractal
        else if advances d tip price then none
        else observeTieBase d kind tip base (i + 1) u v turned counter ps

def breakTieBase (d : Dir) (before after : List (Pen P)) : Option SegTermKind :=
  match (stdFeatureSeq d (featureSeq d before)).getLast?, after with
  | some l, f :: s :: t :: rest =>
    if f.dir = d || s.dir ≠ d || t.dir = d || !decide (overlapsList f.range [s.range, t.range])
      then none
    else
      let tip := f.start.pivot.extreme
      if !advances d (if d = .up then l.range.hi else l.range.lo) tip then none
      else
        let m := elem f before.length
        let mode := if hasFeatureGap l m then SegTermKind.secondFractal else SegTermKind.noGap
        observeTieBase d mode tip f.stop.pivot.extreme (before.length + 1) [m] [] false false (s :: t :: rest)
  | _, _ => none

def markTieBase (d : Dir) (tip base L : P) (i last : Nat) : List (Pen P) → Nat
  | [] => last
  | p :: ps =>
    if p.dir ≠ d then
      if (p.start.pivot.extreme ≠ tip ∧ advances d.flip L p.stop.pivot.extreme) ∨
         (p.start.pivot.extreme = tip ∧ advances d.flip base p.stop.pivot.extreme) then last
      else if advances d L p.stop.pivot.extreme ∨ p.stop.pivot.extreme = L then
        markTieBase d tip base p.stop.pivot.extreme (i + 1) i ps
      else markTieBase d tip base L (i + 1) last ps
    else markTieBase d tip base L (i + 1) last ps

def cutAtTieBase (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat) : Option (Cut P) := do
  let j := markTieBase d f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k)
  if j = 0 then return ⟨f, 0⟩
  let p ← (f :: xs)[j]?
  let g ← splice? f p
  return ⟨g, j⟩

def atTimeTieBase (i carry : Nat) (ps : List (Pen P)) : Option (Win P) := do
  let a ← ps.head?
  (sizes ps.length).findSome? fun n => do
    let chunk := ps.take n
    let after := ps.drop n
    let r ← breakTieBase a.dir chunk after
    let s ← segmentOfPens i (some r) chunk
    let f ← after.head?
    let k := after.length - 1
    let c ← if r = .noGap then cutAtTieBase a.dir f after.tail k else some ⟨f, 0⟩
    return ⟨⟨s, i + carry + n, some k⟩, n, c⟩

def walkTieBase (pos : Nat → Nat) (ps : List (Pen P)) : Nat → List (Row P)
  | 0 => []
  | fuel + 1 =>
    match ps.inits.findSome? (atTimeTieBase 0 0) with
    | none => (openRow 0 0 ps).toList.map (rowAt pos)
    | some w =>
      let k := w.row.confirmIdx.getD 0
      let (qs, h) := reduceB1 w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))
      rowAt pos w.row :: walkTieBase (shift pos w.size w.cut.extra (k - w.cut.extra) h) qs fuel

def traceV12b (pens : List (Pen P)) (start : Nat) : List (Row P) :=
  let ps := pens.drop start
  walkTieBase (start + ·) ps ps.length

-- ============ V13: 恢复项 13（去掉确认笔并入，其余同 D3）============
def reduceNoSweep (c : Cut P) (_ : Option SegTermKind) (_ : Nat) (xs : List (Pen P)) : List (Pen P) × Nat :=
  (c.apply xs, 0)

def traceV13 (pens : List (Pen P)) (start : Nat) : List (Row P) :=
  traceBWith breakPure81 reduceNoSweep pens start

-- ============ V17: 恢复项 17（按切点位置优先而非按确认时刻，其余同 D3）============
def winnerByPos (i carry : Nat) (ps : List (Pen P)) : Option (Win P) := do
  let a ← ps.head?
  (sizes ps.length).findSome? fun n => do
    let chunk := ps.take n
    let after := ps.drop n
    let r ← breakPure81 a.dir chunk after
    let s ← segmentOfPens i (some r) chunk
    let f ← after.head?
    let k ← after.inits.findSome? fun pref =>
      match breakPure81 a.dir chunk pref with
      | some _ => some (pref.length - 1)
      | none => none
    let c ← if r = .noGap then cutAt a.dir f after.tail k else some ⟨f, 0⟩
    return ⟨⟨s, i + carry + n, some k⟩, n, c⟩

def walkV17 (pos : Nat → Nat) (ps : List (Pen P)) : Nat → List (Row P)
  | 0 => []
  | fuel + 1 =>
    match winnerByPos 0 0 ps with
    | none => (openRow 0 0 ps).toList.map (rowAt pos)
    | some w =>
      let k := w.row.confirmIdx.getD 0
      let (qs, h) := reduceB1 w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))
      rowAt pos w.row :: walkV17 (shift pos w.size w.cut.extra (k - w.cut.extra) h) qs fuel

def traceV17 (pens : List (Pen P)) (start : Nat) : List (Row P) :=
  let ps := pens.drop start
  walkV17 (start + ·) ps ps.length

-- ============ V14_Strict: 确认笔并入改为严格包含（仅供探针参考）============
def sweep1Strict (a : Pen P) : List (Pen P) → Cut P
  | _ :: b :: _ =>
    if a.range.lo < b.range.lo ∧ b.range.hi < a.range.hi then
      match splice? a b with
      | some g => ⟨g, 2⟩
      | none => ⟨a, 0⟩
    else ⟨a, 0⟩
  | _ => ⟨a, 0⟩

def edit1Strict : Nat → List (Pen P) → List (Pen P) × Nat
  | _, [] => ([], 0)
  | 0, a :: as => let c := sweep1Strict a as; (c.apply as, c.extra)
  | j + 1, a :: as => let (bs, e) := edit1Strict j as; (a :: bs, e)

def reduceB1Strict (c : Cut P) (kind : Option SegTermKind) (k : Nat) (xs : List (Pen P)) :=
  if kind = some .noGap then edit1Strict (k - c.extra) (c.apply xs)
  else (c.apply xs, 0)

def traceV14Strict (pens : List (Pen P)) (start : Nat) : List (Row P) :=
  traceBWith breakPure81 reduceB1Strict pens start

-- ============ 评测工具 ============
def cases26 : List (String × List (Pen ℚ)) :=
  [("79-upper", q79_upper), ("79-lower", q79_lower), ("79-lower-mod", q79_lower_mod),
   ("79-upper-nt1", q79_upper_nt1), ("79-upper-nt2", q79_upper_nt2),
   ("81-1a", q81_1a), ("81-1b", q81_1b), ("81-1c", q81_1c),
   ("81-1d", q81_1d), ("81-1e", q81_1e), ("81-1f", q81_1f),
   ("81-1g", q81_1g), ("81-1h", q81_1h), ("81-1i", q81_1i),
   ("81-2a", q81_2a), ("81-2b", q81_2b), ("81-2c", q81_2c),
   ("81-2d", q81_2d), ("81-2e", q81_2e), ("81-2f", q81_2f),
   ("81-2g", q81_2g), ("81-2h", q81_2h), ("81-2i", q81_2i),
   ("78-52", q78_52), ("67-28-up", q67_28_up), ("67-28-down", q67_28_down)]

def fmtK : Option SegTermKind → String
  | none => "O" | some .noGap => "N" | some .secondFractal => "F"

def fmtRows (rs : List SegRow) : String :=
  "[" ++ String.intercalate "," (rs.map fun (a,b,k) => s!"({a}->{b},{fmtK k})") ++ "]"

def eval26 (name : String) (fn : List (Pen ℚ) → Nat → List SegRow) : IO Unit := do
  let run (ps : List (Pen ℚ)) := fn ps 0
  let s4 := scoreR2_drawn4 run
  let s5 := scoreR2_textMod5 run
  let s17 := scoreR2_rest17 run
  let s26 := scoreAll26GradeAB run
  let mut diffs : List String := []
  for (cname, ps) in cases26 do
    let r := fn ps 0
    let d3 := projRows (traceD3 ps 0)
    if r != d3 then
      diffs := diffs ++ [s!"{cname}: got {fmtRows r} vs D3 {fmtRows d3}"]
  IO.println s!"[26] {name}: drawn4={s4}/4 textMod5={s5}/5 rest17={s17}/17 all26={s26}/26 | diffs vs D3: {diffs.length}"
  for d in diffs do
    IO.println s!"    {d}"

def nextSeed (s : Nat) : Nat := (48271 * s) % 2147483647

def genRandom (seed : Nat) (n : Nat) (maxP : Nat) (firstUp : Bool) : Nat × List Int := Id.run do
  let mut s := nextSeed seed
  let mut x := if firstUp then s % maxP else 1 + (s % maxP)
  let mut rev : List Int := [Int.ofNat x]
  let mut up := firstUp
  for _ in [:n] do
    s := nextSeed s
    let y :=
      if up then
        let span := maxP - x
        x + 1 + (s % span)
      else
        s % x
    x := y
    up := !up
    rev := Int.ofNat x :: rev
  return (s, rev.reverse)

def isPrefix {α} [BEq α] (xs ys : List α) : Bool := xs == ys.take xs.length

structure CheckRes where
  total : Nat := 0
  badConf : Nat := 0
  badOpen : Nat := 0
  rewrites : Nat := 0
  diffMain : Nat := 0
  diffD3 : Nat := 0
  diffNext : Nat := 0
  witBadConf : Option String := none
  witBadOpen : Option String := none
  witRewrite : Option String := none
  witDiffD3 : Option String := none
  deriving Inhabited

def fmtDir (d : Dir) : String := if d = .up then "UP" else "DN"

def checkOne (tr : List (Pen Int) → Nat → List (Row Int)) (dir : Dir) (xs : List Int) (st : CheckRes) : CheckRes := Id.run do
  let ps := FM33.Eval.fromDir dir xs
  let rows := tr ps 0
  let srows := projRows rows
  let mut bc := false
  let mut bo := false
  for r in srows do
    if !decide (RawSegValid ps r) then
      if r.2.2.isSome then bc := true else bo := true
  let mut rw := false
  let mut rwK := 0
  let fullConf := projRows (confirmedRows rows)
  for k in [3:ps.length] do
    let preConf := projRows (confirmedRows (tr (ps.take k) 0))
    if !isPrefix preConf fullConf then
      rw := true; rwK := k; break
  let mrows := runC1 ps 0
  let d3rows := projRows (traceD3 ps 0)
  let nrows := projRows (traceGateNext ps 0)
  return {
    total := st.total + 1
    badConf := st.badConf + bc.toNat
    badOpen := st.badOpen + bo.toNat
    rewrites := st.rewrites + rw.toNat
    diffMain := st.diffMain + (srows != mrows).toNat
    diffD3 := st.diffD3 + (srows != d3rows).toNat
    diffNext := st.diffNext + (srows != nrows).toNat
    witBadConf := if bc && st.witBadConf.isNone then some s!"{fmtDir dir} {xs} => {fmtRows srows}" else st.witBadConf
    witBadOpen := if bo && st.witBadOpen.isNone then some s!"{fmtDir dir} {xs} => {fmtRows srows}" else st.witBadOpen
    witRewrite := if rw && st.witRewrite.isNone then
      some s!"{fmtDir dir} {xs} k={rwK}: pre={fmtRows (projRows (confirmedRows (tr (ps.take rwK) 0)))} full={fmtRows fullConf}"
      else st.witRewrite
    witDiffD3 := if srows != d3rows && st.witDiffD3.isNone then
      some s!"{fmtDir dir} {xs}: var={fmtRows srows} D3={fmtRows d3rows}"
      else st.witDiffD3
  }

partial def dfs (p lim : Nat) (tr : List (Pen Int) → Nat → List (Row Int)) (dir : Dir) (up : Bool)
    (depth : Nat) (x : Nat) (vs : Array Int) (st : CheckRes) : CheckRes := Id.run do
  let mut st := st
  if depth ≥ 6 then
    st := checkOne tr dir vs.toList st
  if depth < lim then
    for y in [:p+1] do
      if (if up then x < y else y < x) then
        st := dfs p lim tr dir (!up) (depth + 1) y (vs.push (.ofNat y)) st
  return st

def runBatchStr (name : String) (tr : List (Pen Int) → Nat → List (Row Int)) : String := Id.run do
  let mut stE : CheckRes := {}
  for d in [Dir.up, .down] do
    for x in [:5] do
      stE := dfs 4 8 tr d (d == .up) 0 x #[.ofNat x] stE
  let mut stR : CheckRes := {}
  for (base, p) in [(20261205, 8), (20269999, 16)] do
    for n in [12:25] do
      let mut seed := (base + n * 1000003) % 2147483647
      for dir in [Dir.up, .down] do
        for _ in [:200] do
          let (next, xs) := genRandom seed n p (dir == .up)
          seed := next
          stR := checkOne tr dir xs stR
  let mut lines : List String := [
    s!"[ENUM 0..4, 6..8] {name}: total={stE.total} badConf={stE.badConf} badOpen={stE.badOpen} rw={stE.rewrites} diffMain={stE.diffMain} diffD3={stE.diffD3} diffNext={stE.diffNext}"
  ]
  if let some w := stE.witBadConf then lines := lines ++ [s!"    E.badConf: {w}"]
  if let some w := stE.witBadOpen then lines := lines ++ [s!"    E.badOpen: {w}"]
  if let some w := stE.witRewrite then lines := lines ++ [s!"    E.rw: {w}"]
  if let some w := stE.witDiffD3 then lines := lines ++ [s!"    E.diffD3: {w}"]
  lines := lines ++ [
    s!"[RAND 12..24]    {name}: total={stR.total} badConf={stR.badConf} badOpen={stR.badOpen} rw={stR.rewrites} diffMain={stR.diffMain} diffD3={stR.diffD3} diffNext={stR.diffNext}"
  ]
  if let some w := stR.witBadConf then lines := lines ++ [s!"    R.badConf: {w}"]
  if let some w := stR.witBadOpen then lines := lines ++ [s!"    R.badOpen: {w}"]
  if let some w := stR.witRewrite then lines := lines ++ [s!"    R.rw: {w}"]
  if let some w := stR.witDiffD3 then lines := lines ++ [s!"    R.diffD3: {w}"]
  return String.intercalate "\n" lines

end Step5Probe

def main : IO Unit := do
  let variants : List (String × (List (Chan.Defs.Base.Pen ℚ) → Nat → List FM33.Table2474.SegRow)) :=
    [("D3", fun ps s => FM33.Table2474.projRows (FM33.Combo.Variants.traceD3 ps s)),
     ("V2_OrigBase", fun ps s => FM33.Table2474.projRows (Step5Probe.traceV2 ps s)),
     ("V4_AbortFirst", fun ps s => FM33.Table2474.projRows (Step5Probe.traceV4 ps s)),
     ("V10_NoFirstAbsorb", fun ps s => FM33.Table2474.projRows (Step5Probe.traceV10 ps s)),
     ("V12a_TieAtL", fun ps s => FM33.Table2474.projRows (Step5Probe.traceV12a ps s)),
     ("V12a_FullSweep", fun ps s => FM33.Table2474.projRows (Step5Probe.traceV12aSweep ps s)),
     ("V12b_TieAtBase", fun ps s => FM33.Table2474.projRows (Step5Probe.traceV12b ps s)),
     ("V13_NoConfirmAbsorb", fun ps s => FM33.Table2474.projRows (Step5Probe.traceV13 ps s)),
     ("V17_ByPosition", fun ps s => FM33.Table2474.projRows (Step5Probe.traceV17 ps s)),
     ("V14_StrictSweep1", fun ps s => FM33.Table2474.projRows (Step5Probe.traceV14Strict ps s))]
  for (name, fn) in variants do
    Step5Probe.eval26 name fn
    (← IO.getStdout).flush
  IO.println "=== BATCH CHECKS (parallel) ==="
  let ivariants : List (String × (List (Chan.Defs.Base.Pen Int) → Nat → List (FM33.Absorb.Row Int))) :=
    [("D3", FM33.Combo.Variants.traceD3),
     ("V2_OrigBase", Step5Probe.traceV2),
     ("V4_AbortFirst", Step5Probe.traceV4),
     ("V10_NoFirstAbsorb", Step5Probe.traceV10),
     ("V12a_TieAtL", Step5Probe.traceV12a),
     ("V12a_FullSweep", Step5Probe.traceV12aSweep),
     ("V12b_TieAtBase", Step5Probe.traceV12b),
     ("V13_NoConfirmAbsorb", Step5Probe.traceV13),
     ("V17_ByPosition", Step5Probe.traceV17),
     ("V14_StrictSweep1", Step5Probe.traceV14Strict)]
  let tasks ← ivariants.mapM fun (name, tr) => IO.asTask (pure (Step5Probe.runBatchStr name tr))
  for t in tasks do
    match t.get with
    | .ok s => IO.println s; (← IO.getStdout).flush
    | .error e => IO.println s!"ERR: {e}"
