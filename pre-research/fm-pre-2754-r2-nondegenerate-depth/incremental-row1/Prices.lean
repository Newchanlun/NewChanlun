import Batch
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level
open ChanLab.Tower R2.CanonDeep R2.StreamDepth Scratch.WF1M9RevLive
namespace R2.RowOne
structure Live where
 seen:Nat
 tail:Option R2.IncrementalTicks.Tail
 levels:Duo ℚ
def empty:Live:=⟨0,none,base⟩
def pushObs (q:Live) (o:Obs):Live:=
 let z:=R2.IncrementalTicks.emit q.tail o
 ⟨q.seen+1,some z.1,match z.2 with | none=>q.levels | some a=>addSealed q.levels a⟩
def push (q:Live) (v:ℚ):Live:=pushObs q (point v q.seen)
def ticks (h:List ℚ) := h.foldl push empty
theorem ticksSnoc (h:List ℚ) (v:ℚ):ticks (h++[v])=push (ticks h) v:=by simp [ticks,List.foldl_append]
open R2.IncrementalTicks in
theorem tracked {q:Live} {m:Machine} (os:List Obs)
 (ht:q.tail=m.tail) (hr:q.levels=runSeg (closedList m)):
 let r:=os.foldl pushObs q
 let m':=os.foldl put m
 r.tail=m'.tail ∧ r.levels=runSeg (closedList m') := by
 induction os generalizing q m with
 | nil=>exact ⟨ht,hr⟩
 | cons o os ih=>
   apply ih (q:=pushObs q o) (m:=put m o)
   · simp [pushObs,put,ht]
   · change (match (emit q.tail o).2 with | none=>q.levels | some a=>addSealed q.levels a)=_
     rw [eventLaw,ht,hr]
     cases (emit m.tail o).2 <;> simp [runSeg,List.foldl_append]
theorem seqTime (q:Live) (h:List ℚ):
 h.foldl push q=(obsFrom q.seen h).foldl pushObs q := by
 induction h generalizing q with | nil=>rfl | cons v h ih=>exact ih (pushObs q (point v q.seen))
theorem stream (h:List ℚ):(ticks h).levels=runSeg (closedTicks h).items := by
 let obs:=obsFrom 0 h
 have sim:=tracked (q:=empty) (m:=R2.IncrementalTicks.empty) obs rfl rfl
 change _ ∧ _=runSeg (R2.IncrementalTicks.closedList (R2.IncrementalTicks.run obs)) at sim
 have eq:ticks h=obs.foldl pushObs empty:=seqTime _ _
 rw [eq,sim.2,R2.IncrementalTicks.closedCorrect];rfl
theorem actual (h:List ℚ):
 rowRead (ticks h).levels=(confirmedCuts rule .firstSegment (closedTicks h))[1]? := by
 rw [stream];exact layer ⟨_,R2.RowZero.sealedZigzag h⟩
def identities (s:Duo ℚ) :=pairs ((rowRead s).getD [])
theorem everyPrefix (h:List ℚ) (n:Nat):identities (ticks (h.take n)).levels=reader.val.confirmedOn 1 (h.take n):=by
 unfold identities;rw [actual];rfl
#print axioms everyPrefix
end R2.RowOne
