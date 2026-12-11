import ChanLab.Proved.Fin.Xidx.TwoCenters

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Center ChanLab.Signal
open ChanLab.Fin.Xidx

namespace WeightCells
def tape (w : ℚ) := mix w (1-w) (P .a) (Q .a)
def segKey {α} [LinearOrder α] (s : Seg α) : String :=
  (if s.dir == .up then "+" else "-") ++ s!"{s.source.first}:{s.source.last}"
def centerKey {α} [LinearOrder α] (z : Center α) : String :=
  s!"{z.start}:{z.stop}@{String.intercalate "," (z.cover.map segKey)}"
def branchCode : RelPos → String
  | .separatedUp => "U" | .separatedDown => "D" | .expansionUp => "E+"
  | .expansionDown => "E-" | .coresOverlap => "O"
def observedPair {α} [LinearOrder α] (ss : List (Seg α)) : String :=
  match greedyCenters .maxExt ss 0 ss.length with
  | [a,b] => centerKey a ++ "|" ++ centerKey b ++ "|" ++ branchCode (relPos a.zZone b.zZone)
  | zs => s!"count={zs.length}"
def official (w : ℚ) : String := observedPair (parse (tape w))
def parseGeneric {α} [LinearOrder α] (vs : List α) :=
  ((segmentBase ⟨.up⟩ oldPenRule 0 .main).build (vs.map fun x => (⟨x,x,le_rfl⟩ : Bar α))).seq.items
theorem officialEntry (w : ℚ) : parseGeneric (tape w) = parse (tape w) := rfl

def detailed (w : ℚ) : String := Id.run do
  let vs := tape w; let ss := parse vs
  let norm := klineNormalize ⟨.up⟩ (vs.map point)
  let pen := parsePens oldPenRule norm
  let cs := greedyCenters .maxExt ss 0 ss.length
  let zone (z : Center ℚ) := let u := z.zZone; s!"{u.core.lo},{u.core.hi},{u.hull.lo},{u.hull.hi}"
  return s!"{norm.length}\t{pen.length}\t{ss.length}\t{String.intercalate "|" (cs.map zone)}\t{observedPair ss}"
end WeightCells
