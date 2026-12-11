import GRFinite

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower ChanLab.Tower
open R2.CanonDeep R2.StreamDepth R2.Delayed R2.Whole R2.WholeDeep R2.LivePair R2.AllDepth
namespace R2.GeneralRead

/-- 给定旧报价时点的第 i 个身份，在后来实返表取出第 i 个父；
    两拍分别使用自己的坐标表，返回同一对存在的原段边界。 -/
theorem rawParent {h g : List ℚ} (p : h <+: g) (k : Nat) {s u : S}
    (atH : here h k=some s) (atG : here g k=some u)
    {path : List Nat} {ps : List (Finished u.items)} (sol : result k u=some (path,ps))
    {i : Nat} {id : Nat×Nat} (saved : (readHistory h k)[i]?=some id) :
    ∃ (f : Finished u.items) (lo hi : Nat), ps[i]?=some f ∧ (f.first,f.stop)=id ∧
      s.raw[id.1]?=some lo ∧ s.raw[id.2]?=some hi ∧
      u.raw[f.first]?=some lo ∧ u.raw[f.stop]?=some hi ∧ lo<hi := by
  obtain ⟨f,pick,idEq⟩ := readParent p k atG sol saved
  subst id
  obtain ⟨v,hereV,c⟩ := persists p k atH
  cases Option.some.inj (hereV.symm.trans atG)
  rcases finiteSound h k with no|⟨st,last,⟨n,gs⟩,all⟩
  · change (finiteInputs h k).getLast?.join=some s at atH; rw [no] at atH; contradiction
  have e : some st=some s := by simpa [here,lastFrame,last] using atH
  cases Option.some.inj e
  have legal := finiteLegal (List.prefix_refl h) k atH
  obtain ⟨fit,_⟩ := runReplay gs k _ (fun z mem=>by
    obtain ⟨_,ze,gz,_⟩ := all _ mem; cases Option.some.inj ze; exact ⟨gz,legal z mem⟩)
  have pairMem := List.mem_of_getElem? saved
  have b := fit.2 f.stop (List.mem_cons_of_mem 0 (List.mem_map.mpr ⟨_,pairMem,rfl⟩))
  have ord := f.bounded.1
  have l : f.first < s.raw.length := by rw [gs.len]; omega
  have r : f.stop < s.raw.length := by rw [gs.len]; omega
  refine ⟨f,s.raw[f.first],s.raw[f.stop],pick,rfl,List.getElem?_eq_getElem l,List.getElem?_eq_getElem r,?_,?_,?_⟩
  · rw [←getElem?_of_prefix c.2 l,List.getElem?_eq_getElem l]
  · rw [←getElem?_of_prefix c.2 r,List.getElem?_eq_getElem r]
  · exact gs.sorted.rel_get_of_lt (a:=⟨f.first,l⟩) (b:=⟨f.stop,r⟩) ord

#print axioms finiteLegal
#print axioms persists
#print axioms finiteReread
#print axioms readParent
#print axioms rawParent
#print axioms noFailedDelivery
#print axioms oldReplay
#print axioms finiteReplay
#print axioms finiteLiveLift
#print axioms absentIff
#print axioms deliveryCount
end R2.GeneralRead
