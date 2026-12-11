import CountBase
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.TernObs.Market R2.Head.Checked
namespace Phase
def init:CountState:= (Mixed.startAt pol Slack.seed,1)
def word (u:List B):CountState:=u.foldl advance init
theorem stateExact (u:List B):
    word u=project (Mixed.count (R2.Head.stream pol Slack.seed)) (R2.Head.stream pol (Slack.seed++u)):=by
  let k:=R2.Head.stream pol Slack.seed
  have z:project (Mixed.count k) k=init:=by decide +kernel
  have e:=extend u (Mixed.count k) k le_rfl
  have after:u.foldl KlineState.step k=R2.Head.stream pol (Slack.seed++u):=by
    simp only [R2.Head.stream,Machine.run,List.foldl_append,k];rfl
  exact (congrArg (u.foldl advance) z.symm).trans (e.symm.trans (congrArg (project (Mixed.count k)) after))
def predict (s:CountState):Bool:=Mixed.read s.1 && decide ((peek s).val<2)
theorem fromClocks (w:List B) (hh:Slack.clocks w=(.one,7,true,none)):Mixed.DeepLow pol w:=by
  have dep:(base pol w).length=7:=congrArg (fun h:Mixed.Q × Nat × Bool × Option Mixed.Q=>h.2.1) hh
  have low:Mixed.lowFrames (base pol w)=true:=congrArg (fun h:Mixed.Q × Nat × Bool × Option Mixed.Q=>h.2.2.1) hh
  exact ⟨by rw [dep];decide,Mixed.lowFramesOK (base pol w) low⟩
theorem seedDeep:Mixed.DeepLow pol Slack.seed:=by
  have t:=fromClocks Slack.input0 Slack.pre.1
  simpa only [Slack.input0,Slack.v,show pts 0 A C1=[] from rfl,List.append_nil] using t
theorem numeric (u:List B):
    predict (word u)=(Mixed.out (Mixed.stateAt pol Slack.seed u) &&
       decide ((scanLocalFractals (norm pol (Slack.seed++u))).length%5<2)):=by
  simp only [predict];congr 1
  · have a:(word u).1=u.foldl Mixed.feed init.1:=by
      have h (v:List B) (s:CountState):(v.foldl advance s).1=v.foldl Mixed.feed s.1:=by
        induction v generalizing s with
        | nil=>rfl
        | cons x t ih=>exact ih (advance s x)
      exact h u init
    rw [a,Mixed.deepSignal _ _ seedDeep];apply Mixed.detector
  · rw [stateExact,peekRead _ (R2.Head.stream pol (Slack.seed++u)) (R2.Head.sane pol (Slack.seed++u))]
    rw [show (R2.Head.stream pol (Slack.seed++u)).read=norm pol (Slack.seed++u) from klineMachine_refines pol _]
#print axioms numeric
end Phase
