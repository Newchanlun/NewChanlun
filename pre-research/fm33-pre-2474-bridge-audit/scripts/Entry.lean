import ChanExplore.PenBridgeSegLand
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
open ChanExplore.PenBridgeSegLand
namespace EntryAudit
def showSegs (ss : List (Seg Int)) := ss.map fun s => (s.dir == .up,s.range.lo,s.range.hi,s.source.first,s.source.last)
def actual := ((segmentBase ⟨.up⟩ oldPenRule 0 .main).build sample79Bars).seq.items
def candidate := ((patchedSegmentBase ⟨.up⟩ oldPenRule 0 .main).build sample79Bars).seq.items
#eval showSegs actual
#eval showSegs candidate
end EntryAudit
