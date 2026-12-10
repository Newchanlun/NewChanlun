import Next
import Spliced
open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Base Chan.Defs.Level
open R2.StreamDepth R2.CanonDeep Scratch.WF1M9RevLive FinOF1.Quote FinOF1.Spliced
namespace FinGrid.Pauses
set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
def first10 : List ℚ := [0,1,0,1,0,1,0,1,0,1]
def stay (H:Nat) : List ℚ := first10 ++ List.replicate (H+1) 0
def home := stay 0
theorem shared (H:Nat):stay H=home++List.replicate H (0:ℚ) := by
 simp [stay,home,List.replicate_succ,List.append_assoc]
def resume9 : List ℚ := [1,0,1,0,1,0,1,0,1]
def hdObs := obsFrom 1 first10.tail
def old := hdObs.foldl advance (initial (point 0 0))
theorem oldPrev : old.prev=point 1 9 := by decide +kernel
theorem oldDir : old.dir=some .up := by decide +kernel
def paused (H:Nat) : State :=
 ⟨point 0 (10+H),mergeO (point 1 9) (point 0 (10+H)),old.first,some .down,old.cur::old.rev⟩
theorem beforeHold (H:Nat):advance old (point 0 (10+H))=paused H := by
 simp [advance,oldPrev,oldDir,paused,rangeStep,point,Bar.strictUp,Bar.strictDown,show ¬(1:ℚ)<0 by decide]
theorem nextHold (H:Nat):advance (paused H) (point 0 (10+(H+1)))=paused (H+1) := by
 simp [advance,paused,rangeStep,point,Bar.strictUp,Bar.strictDown,mergeO,hullInterval,Span.join,
   min_eq_left (show 9≤10+H by omega), min_eq_left (show 9≤10+(H+1) by omega),
   max_eq_right (show 9≤10+H by omega), max_eq_right (show 9≤10+(H+1) by omega),
   min_eq_left (show 10+H≤10+(H+1) by omega), max_eq_right (show 10+H≤10+(H+1) by omega)]
theorem foldWait (H:Nat):
 (obsFrom 10 (List.replicate (H+1) 0)).foldl advance old=paused H := by
 induction H with
 | zero=>exact beforeHold 0
 | succ H ih=>
   rw [List.replicate_succ',obs_append,List.foldl_append,ih]
   simp only [List.length_replicate,obsFrom,List.foldl_cons,List.foldl_nil]
   exact nextHold H
theorem remapSuffix (H n:Nat) (h:10≤n) (l:List ℚ):
 (obsFrom n l).map (mo (warp 9 H))=obsFrom (n+H) l := by
 induction l generalizing n with
 | nil=>rfl
 | cons a l ih=>
   simp only [obsFrom,List.map_cons]
   have he : mo (warp 9 H) (point a n)=point a (n+H) := by
     change point a (if n≤9 then n else n+H)=_;rw [ite_eq_right (by omega)]
   rw [he,ih (n+1) (by omega),show n+1+H=n+H+1 by omega]

/-- 两格路径：第 11 笔刚发 [0,9)，此后反复同价 H 笔不发；接回原路径后仍能真实发布。 -/
theorem stutter (H:Nat) (suffix:List ℚ) (k:Nat):
 reader.val.confirmedOn k (stay H ++ suffix) = reader.val.confirmedOn k (home ++ suffix) := by
 let f:=warp 9 H
 have mm : (obsFrom 0 first10).map (mo f)=obsFrom 0 first10 := by rfl
 have left : obsFrom 0 (stay H++suffix)=
   point 0 0 :: (hdObs ++ obsFrom 10 (List.replicate (H+1) 0) ++ obsFrom (11+H) suffix) := by
   unfold stay;rw [obs_append,obs_append]
   change ((point 0 0 :: hdObs) ++ obsFrom 10 _) ++ obsFrom _ _=_
   rw [show 0+(first10 ++ List.replicate (H+1) (0:ℚ)).length=11+H by simp [first10];omega];rfl
 have right : (obsFrom 0 (home++suffix)).map (mo f)=
    point 0 0 :: (hdObs ++ [point 0 (10+H)] ++ obsFrom (11+H) suffix) := by
   unfold home stay;rw [obs_append,obs_append,List.map_append,List.map_append,mm]
   change ((point 0 0 :: hdObs) ++ [point 0 (10+H)]) ++ (obsFrom 11 suffix).map (mo f)=_
   rw [remapSuffix H 11 (by decide)];rfl
 have norm : closedObs (obsFrom 0 (stay H++suffix))=
    closedObs ((obsFrom 0 (home++suffix)).map (mo f)) := by
   rw [left,right,closedObs,closedObs,List.foldl_append,List.foldl_append,List.foldl_append,List.foldl_append]
   simp only [show hdObs.foldl advance (initial (point 0 0))=old from rfl,foldWait,List.foldl_cons,List.foldl_nil,beforeHold]
 have b:closedTicks (stay H ++ suffix)=FinOF1.Tower.alt f (closedTicks (home++suffix)) := by
   have e:(closedTicks (stay H++suffix)).items=(FinOF1.Tower.alt f (closedTicks (home++suffix))).items :=
     (congrArg AltSeq.items norm).trans (closedMap f _)
   generalize closedTicks (stay H++suffix)=a at *
   generalize FinOF1.Tower.alt f (closedTicks (home++suffix))=b at *
   cases a;cases b;congr
 change pairs (((ChanLab.Tower.confirmedCuts _ _ (closedTicks _))[k]?).getD [])=_
 rw [b,FinOF1.Tower.cuts];rfl
theorem twoPriceDelay (H:Nat) :
 (∀ h≤H,reader.val.confirmedOn 0 (stay h)=[(0,9)]) ∧
 reader.val.confirmedOn 0 (stay H ++ resume9)=[(0,9),(9,18)] ∧
 (∀ x∈stay H++resume9,x=0 ∨ x=1) := by
 refine ⟨?_,?_,?_⟩
 · intro h _;have e:=stutter h [] 0; rw [List.append_nil,List.append_nil] at e
   rw [e];decide +kernel
 · rw [stutter];decide +kernel
 · intro x hx;simp [stay,first10,resume9] at hx;tauto
#print axioms twoPriceDelay
end FinGrid.Pauses
