import Envelope
import Gaps
import Tight
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level ChanLab.Tower R2.CanonDeep R2.StreamDepth Scratch.WF1M9RevLive
namespace R2.RowZero
def readPairs (s:Cursor ℚ):List (Nat×Nat):=pairs ((asRow s).getD [])
theorem row0AtEveryPrefix (h:List ℚ) (n:Nat):
 readPairs (fromPrices (h.take n)).row=reader.val.confirmedOn 0 (h.take n) := by
 unfold readPairs;rw [actual];rfl
theorem stillStopped (q:Ticker) (hn:q.row.pending=none) (more:List ℚ):
 (more.foldl addPrice q).row=q.row := by
 induction more generalizing q with
 | nil=>rfl
 | cons v vs ih=>
   have e:(addPrice q v).row=q.row:=by
     unfold addPrice ingest
     cases hh:(R2.IncrementalTicks.emit q.tail (point v q.seen)).2 <;> simp [feed,hn,hh]
   exact (ih _ (e ▸ hn)).trans e
theorem realDead (extra:List ℚ) :
 (confirmedCuts rule .firstSegment (closedTicks (stopHistory++extra)))[0]?=none := by
 rw [←actual]
 have eq:fromPrices (stopHistory++extra)=extra.foldl addPrice (fromPrices stopHistory):=by
   simp [fromPrices,List.foldl_append]
 rw [eq,stillStopped _ (Option.isNone_iff_eq_none.mp strictDead.1)];exact strictDead.2
#print axioms row0AtEveryPrefix
#print axioms realDead
end R2.RowZero
