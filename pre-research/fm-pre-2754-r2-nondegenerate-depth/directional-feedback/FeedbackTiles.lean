import FeedbackCore
import DirectionalFamily
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Limits
open Chan.Proofs.InterfaceLaws Chan.Proofs.CanonicalTower ChanLab.Tower ChanLab.Signal
open R2.Directional R2.CanonDeep R2.StreamDepth R2.UniversalStream
namespace R2.Feedback

/-- 取真实反馈读法所选的账，不规定它等于建立几何塔时用的那一本。 -/
theorem cellRead (pol : CenterPolicy) (w : Nat → E) {n step : Nat} (hw : Strict w n)
    {j : Nat} (hj : j<n) :
    let xs := (st (fine w) (9*n) step).items
    ∃ g : Finished (xs.take (9*j+9)), readBlock pol xs (9*j) (9*j+9) = some ⟨.directed,[g]⟩ ∧
      g.first=9*j ∧ g.stop=9*j+9 ∧ classifyTrend g=some (kind (w j)) := by
  let xs := (st (fine w) (9*n) step).items
  obtain ⟨f,ha,hb,hc⟩ := certifiedRow w hw j hj (h:=step)
  have co : BlockRule.coarsen xs (9*j) (9*j+9) .firstSegment = some (seg (w j) j (9*step)) :=
    coarsenCell (hw j hj) (by simp [xs,st,items]; omega) (slice9 w hj step)
  have net : target xs (9*j) (9*j+9) = some (kind (w j)) := by
    unfold target;rw [co];exact netSeg _ (hw j hj) _ _
  exact whole_directed pol f ha hb net hc

theorem cellsKeepAll (pol : CenterPolicy) (w : Nat → E) {n step : Nat} (hw : Strict w n)
    (hp : 0<step) (k : Nat) :
    0 :: localEnds pol k (st (fine w) (9*n) step) = marks n 9 := by
  let xs := (st (fine w) (9*n) step).items
  have seq (m a : Nat) (sum : a+m=n) :
      let cs := vlist m (fun j=>9*(a+j+1))
      ends (readPairs pol xs (9*a) cs)=cs := by
    induction m generalizing a with
    | zero => rfl
    | succ m ih =>
      obtain ⟨g,hg,_,gb,_⟩ := cellRead pol w hw (step:=step) (j:=a) (by omega)
      dsimp only;rw [vl_succ]
      have remEq := ih (a+1) (by omega)
      have h1 : 9*(a+0+1)=9*a+9 := by omega
      have h2 : (fun j : Nat=>9*(a+(j+1)+1)) = (fun j =>9*(a+1+j+1)) := by funext j;omega
      rw [h1,h2]
      have gEq : readBlock pol xs (9*a) (9*a+9) = _ := hg
      simp [readPairs,ends,mark,gEq,view,gb]
      change ends (readPairs pol xs (9*a+9) _) = _
      rw [show 9*a+9=9*(a+1) by omega,remEq]
  have cr := emittedRow w hp hw k
  change 0 :: ends (readPairs pol xs 0 (confirmedWalk rule k xs [] 0)) = _
  have step0 := emittedWalk w hp hw k n 0 (by omega) []
  change confirmedWalk rule k xs [] 0 = _ at step0
  rw [step0,show 0=9*0 from rfl,seq n 0 (by omega)]
  simpa only [step0] using (show 0 :: confirmedWalk rule k xs [] 0 = _ from cr)

theorem tileFeed (pol : CenterPolicy) (w : Nat → E) {n step : Nat} (hw : Strict w n)
    (hn : 0<n) (hp : 0<step) (k : Nat) :
    feed pol k (st (fine w) (9*n) step) = some (st w n (9*step)) := by
  have asc := ascendRow w hn hp hw
  have raw := (ascend_info _ _ _ _ asc).2
  change marks n (9*step) = project (st (fine w) (9*n) step) (marks n 9) at raw
  simp only [feed,cellsKeepAll pol w hw hp k,←raw,asc,Option.map_some]

#print axioms cellsKeepAll
#print axioms tileFeed
end R2.Feedback
