module
public import Market
namespace Technical
open Chan.Defs Chan.Defs.Base
open ChanLab.Signal.NT17Reversal (history)
set_option maxRecDepth 200000
set_option maxHeartbeats 0

public theorem original143 :
    history.length = 143 ∧ (norm history).length = 143 ∧
    (scanLocalFractals (norm history)).length = 141 ∧ (pens history).length = 11 ∧
    ((trace history).map fun s => (s.toSeg.source.first,s.toSeg.source.last,s.endedBy.isSome,
      s.toSeg.entry,s.toSeg.exit)) = [(1,138,false,26,35)] ∧ (closed history).items = [] := by decide +kernel

public theorem rawLow :
    quotes.length = 1710 ∧ quotes.all (0 < ·) = true ∧
    (quotes.zipIdx.filter (fun (v,_) => v ≤ 2)) = [(2,856)] ∧
    quotes.extract 855 858 = [131/64,2,175/32] := by decide +kernel
end Technical
