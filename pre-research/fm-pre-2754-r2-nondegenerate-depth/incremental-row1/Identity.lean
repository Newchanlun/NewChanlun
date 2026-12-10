import Prices
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level R2.StreamDepth Scratch.WF1M9RevLive
namespace R2.RowOne
def event (s t:Duo ℚ):Option (Nat×Nat):=
 if s.high.off<t.high.off then some (s.topRev.headD 0,t.low.off) else none
private theorem appendRule (s:Duo ℚ) (a:Seg ℚ) :
 let t:=addSealed s a
 t.topRev=if s.high.off<t.high.off then t.low.off::s.topRev else s.topRev := by
 by_cases q:s.low.off<(R2.RowZero.feed (some 19) s.low a).off
 · cases e:front s.low a <;> simp [addSealed,q,e]
 · simp [addSealed,q]
private theorem mapLen {s:Duo ℚ} {xs:List (Seg ℚ)} (sp:Spec xs s) :
 s.topRev.length=(R2.RowZero.marksOf s.high).length := by
 obtain ⟨_,_,_,_,_,eq⟩:=sp
 simpa [proj] using congrArg List.length eq
private theorem listRead {s:Duo ℚ} {xs:List (Seg ℚ)} (sp:Spec xs s) :
 identities s=pairs s.topRev.reverse := by
 have len:=mapLen sp
 unfold identities rowRead
 split
 · rename_i h;have empty:=List.isEmpty_iff.mp h
   simp [R2.RowZero.marksOf,empty] at len
   obtain ⟨j,e⟩:=List.length_eq_one_iff.mp len
   simp [e,pairs]
 · rfl
theorem stepId {xs:List (Seg ℚ)} {s:Duo ℚ} (sp:Spec xs s) (a:Seg ℚ) :
 identities (addSealed s a)=identities s++(event s (addSealed s a)).toList := by
 rw [listRead sp,listRead (specStep a sp)]
 have e:=appendRule s a
 dsimp only at e
 unfold event;split
 · rename_i ht;rw [ite_eq_left ht] at e
   rw [e]
   have len:=mapLen sp
   cases h:s.topRev with
   | nil=>simp [h,R2.RowZero.marksOf] at len
   | cons x t=>
     simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.headD_cons,Option.toList_some]
     exact pairsSnoc _ _ _
 · rename_i hn;rw [ite_eq_right hn] at e;simp [e]
theorem priceEvent (h:List ℚ) (v:ℚ):
 reader.val.confirmedOn 1 (h++[v])=reader.val.confirmedOn 1 h++
  (event (ticks h).levels (push (ticks h) v).levels).toList := by
 have f (p:List ℚ):identities (ticks p).levels=reader.val.confirmedOn 1 p:=by simpa using everyPrefix p p.length
 rw [←f,←f,ticksSnoc]
 have sp:Spec (closedTicks h).items (ticks h).levels:=by rw [stream];exact specRun _
 unfold push pushObs;dsimp only
 cases (R2.IncrementalTicks.emit (ticks h).tail (point v (ticks h).seen)).2 with
 | none=>simp [event]
 | some a=>exact stepId sp a
#print axioms priceEvent
end R2.RowOne
