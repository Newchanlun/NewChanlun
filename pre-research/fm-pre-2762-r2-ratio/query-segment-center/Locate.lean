import Selected
namespace QSC
open Chan.Defs Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center ChanLab.Fin.Xidx
open QCert QCert.Selected

def dirS (d : Dir) := if d == .up then "+" else "-"
def termS : Option SegTermKind → String
  | none => "open" | some .noGap => "noGap" | some .secondFractal => "secondFractal"
def segInfo (s : Segment ℚ) := (s.firstPen,s.penSpan.last,s.toSeg.source.first,s.toSeg.source.last,termS s.endedBy)
def pref (ps : List (Pen ℚ)) (n : Nat) := (segmentTrace .main (ps.take n) 0).map segInfo
def cuts (ps : List (Pen ℚ)) (n : Nat) := (atTimeMain (ps.take n)).map
  fun (w,k,i,p,j) => (w,termS (some k),i,p.source.first,p.source.last,j)
def compareAt (a b : List (Pen ℚ)) := (List.range (a.length+1)).filterMap fun n =>
  if pref a n != pref b n then some (n,pref a n,pref b n) else none
def diagnose : IO Unit := do
  let a := pens mA; let b := pens mB
  IO.println (repr ((a.zip b).zipIdx.map fun ((p,q),i) =>
    (i,dirS p.dir,p.start.pivot.extremeAt,p.stop.pivot.extremeAt,p.start.pivot.extreme,p.stop.pivot.extreme,
      q.start.pivot.extreme,q.stop.pivot.extreme)))
  IO.println (repr (compareAt a b))
  IO.println (repr ((List.range (a.length+1)).filterMap fun n =>
    if cuts a n != cuts b n then some (n,cuts a n,cuts b n) else none))
#eval diagnose
end QSC
