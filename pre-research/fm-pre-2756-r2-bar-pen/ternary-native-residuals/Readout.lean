import Belt
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec Chan.Proofs.KlineBasics R2.Future R2.TernObs R2.Head.Checked
open T3Local
namespace T3Belt
theorem anchorCert (s:st F) (ok:TopTwo (fun w=>cert w=true) s):
    ∃t,R2.Wipe.anchor s=first::second::t ∧ bottom∈t.map mark := by
  match s with
  | []|[_]=>contradiction
  | a::b::r=>exact (certSpec _).mp (ok.1 a.first (by simp [members]))
/-- 先从五帧入口得到 12 周期的充分界；随后 Threshold 与 Residual 把界降至精确的 11。 -/
theorem lowSink (u:List (Bar F)):bit pol .preferEarlier (seed++u)=false := by
  let full:=norm pol (seed++u)
  obtain ⟨post,rev⟩:=klineNormalize_dropLast_prefix pol seed u
  let init:=stableBars pol seed
  have eq:full=init++post:=rev.symm
  obtain ⟨extra,sc,_⟩:=suffixScan init post
  have split:scanLocalFractals full=scanLocalFractals init++extra:=eq ▸ sc
  have bind:walkPre pol (seed++u) (scanLocalFractals init)=base pol seed:=by
    change (scanLocalFractals init).foldl (penPivots.stepPivots (rawEdge oldPenRule full)) []=_
    rw [eq];exact sameFold _ _ _
  have z:=carry (fun w=>cert w=true) grows pol (seed++u) (scanLocalFractals init) extra split (by
    rw [bind];exact ⟨fixed.2.1.ge,topOK _ fixed.1⟩)
  rcases z with locked|ok
  · exact lockedRead _ _ _ locked
  · obtain ⟨tail,hd,mem⟩:=anchorCert _ ok
    change R2.Wipe.anchor (stack oldPenRule full)=first::second::tail at hd
    have seedYes:live ((R2.Wipe.anchor (stack oldPenRule full)).map mark):=by
      change R2.Wipe.anchor (stack oldPenRule full)=_ at hd
      rw [hd];exact ⟨bottom,mem,by rw [fixed.2.2.2.2.1];exact ⟨by decide,rfl⟩⟩
    have gate:live ((penPivots oldPenRule full .preferEarlier).map mark):=by
      change live ((penPivots.saturatePivots .preferEarlier (rawEdge oldPenRule full)
        (scanLocalFractals full) _ (R2.Wipe.anchor (stack oldPenRule full))).map mark)
      rw [eq] at hd seedYes ⊢
      have inc:old <+: init := by decide +kernel
      obtain ⟨extra,q⟩:=inc
      rw [←q,List.append_assoc] at hd seedYes ⊢
      exact stableLive (extra++post) _ _ ⟨_,hd⟩ seedYes
    simpa only [bit,segView,List.isEmpty_map] using (trueGate oldPenRule full .preferEarlier).mpr gate

def low (n:Nat):=R2.Head.repeatWord pulseBlock n
theorem lowAdd (n k:Nat):low (n+k)=low n++low k:=by
  induction k with
  | zero=>simp [low,R2.Head.repeatWord]
  | succ k ih=>change low (n+k)++pulseBlock = low n++(low k++pulseBlock);rw [ih,List.append_assoc]
theorem periodicRight (k:Nat) (u:List (Bar F)):bit pol .preferEarlier (low (12+k) ++ u)=false := by
  rw [lowAdd,List.append_assoc];exact lowSink _
theorem noPump (i j:Nat) : ¬ Distinguishes (bit pol .preferEarlier) (low (12+i)) (low (12+j)) := by
  rintro ⟨u,h⟩;exact h ((periodicRight i u).trans (periodicRight j u).symm)
#print axioms lowSink
#print axioms periodicRight
#print axioms noPump
end T3Belt
