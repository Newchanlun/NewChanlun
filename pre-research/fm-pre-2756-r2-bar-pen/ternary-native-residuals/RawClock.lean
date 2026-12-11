import Shrink
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec Chan.Proofs.KlineBasics R2.Future R2.TernObs
namespace T3Local

def SealedDrop (pol:InitIncludePolicy) (h:List (Bar F)):Prop :=
  ∃ pre x rest, scanLocalFractals (stableBars pol h)=pre++x::rest ∧
    let s:=walkPre pol h pre
    5≤s.length ∧ (penPivots.stepPivots (E pol h) s x).length<s.length

/-- 只扫已封分型；因此证书对所有未来原始区间后缀生效，而不只是当前预览。 -/
theorem rawSink (pol:InitIncludePolicy) (h:List (Bar F)) (event:SealedDrop pol h)
    (tie:PenTiePolicy) (u:List (Bar F)) : bit pol tie (h++u)=false := by
  obtain ⟨pre,x,rest,part,hi,down⟩:=event
  obtain ⟨pending,rev⟩:=List.dropLast_prefix (norm pol h)
  have full : (norm pol h) = stableBars pol h ++ pending := rev.symm
  obtain ⟨post,sc,_⟩:=suffixScan (stableBars pol h) pending
  have total: scanLocalFractals (norm pol h)=pre++x::(rest++post):=by rw [full,sc,part,List.append_assoc];rfl
  have lk:=(lossLock pol h pre _ x total down).2 hi
  have folded:(scanLocalFractals (stableBars pol h)).foldl (penPivots.stepPivots (E pol h)) [] = base pol h := by
    unfold base;change _=stack _ (stableBars pol h)
    unfold E;rw [full];exact sameFold _ _ _
  apply allSuffixes pol tie h _ u
  rw [←folded,part,List.foldl_append,List.foldl_cons]
  exact lockPersists _ _ _ lk

#print axioms rawSink
end T3Local
