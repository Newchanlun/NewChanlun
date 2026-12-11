import GRConsume

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Limits Chan.Proofs.CanonicalTower ChanLab.Tower
open R2.CanonDeep R2.StreamDepth R2.Nested R2.Delayed R2.Whole R2.WholeDeep R2.LivePair R2.AllDepth
namespace R2.GeneralRead

theorem hereBottom (h : List ℚ) : here h 0=some (Stage.bottom (closedTicks h)) := by
  change ((List.range (h.length+1)).map _).getLast?.join=_
  simp [List.getLast?_map,List.getLast?_range]

private theorem baseArchive (h : List ℚ) : readHistory h 0=archive h := by
  let x := fun j : Nat=>h[j]!
  have reprH : prefixOf x h.length=h := by
    apply List.ext_getElem (by simp [prefixOf])
    intro i _ hj; simp [prefixOf,x]
  exact reprH ▸ ((finiteBook x h.length 0).trans (baseAgrees x h.length))

private theorem failedAfter {h g : List ℚ} {a ws : Table}
    (p : h <+: g) (nonempty : a ≠ []) (propH : offered h=a) (before : snap h=some ws) (after : snap g=none) :
    a <+: readHistory h 0 ∧ a <+: readHistory g 0 ∧
    ∃ s : S, here g 0=some s ∧ result 0 s=none ∧
      ∃ u : S, here g 1=some u ∧ liftPrefix s (readHistory g 0)=some u := by
  have old := latestIn before
  rw [propH,←baseArchive] at old
  have keep : a <+: readHistory g 0 := old.trans (runExt 0 (finiteInputsPrefix p 0)).1
  let s := Stage.bottom (closedTicks g)
  have stuck : result 0 s=none := by
    cases got : result 0 s with
    | none => rfl
    | some out =>
      change (result 0 s).map _=none at after
      rw [got] at after; contradiction
  have ne : readHistory g 0≠[] := by
    intro no; rw [no] at keep
    exact nonempty (List.prefix_nil.mp keep)
  have up := (absentIff g 0).not.mpr ne
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr up)
  refine ⟨old,keep,s,hereBottom _,stuck,u,hu,?_⟩
  simpa only [hereBottom,Option.bind_some] using (finiteLiveLift g 0).trans hu

/-- 已发一块，后拍仍然收到下层且可重升，但后拍没有成功父表可读。 -/
theorem concreteFailure :
    p33 <+: p53 ∧ [(0,21)] <+: readHistory p33 0 ∧ [(0,21)] <+: readHistory p53 0 ∧
    ∃ s : S, here p53 0=some s ∧ result 0 s=none ∧
      ∃ u : S, here p53 1=some u ∧ liftPrefix s (readHistory p53 0)=some u := by
  have p : p33 <+: p53 :=
    (List.take_prefix_take_left (l:=market) (by decide : 33≤44)).trans (List.prefix_append p44 _)
  have pub : offered p33=[(0,21)] := by
    unfold offered
    rw [doubleReal.1]; change ((rawAt p33 1).map _).getD []=_
    rw [doubleReal.2.2.1]; rfl
  exact ⟨p,failedAfter p (by decide) pub doubleReal.2.1 clear44⟩

/-- 把 W5 接口应用于两份具体行情：直接从后拍的父表取第 0 项。 -/
theorem concreteRead :
    let s := Stage.bottom (closedTicks p44)
    ∃ (path : List Nat) (ps : List (Finished s.items)) (f : Finished s.items),
      result 0 s=some (path,ps) ∧ ps[0]?=some f ∧ (f.first,f.stop)=(0,21) := by
  intro s
  have p : p33 <+: p44 := List.take_prefix_take_left (l:=market) (by decide)
  have at0 : (readHistory p33 0)[0]?=some (0,21) :=
    (getElem?_of_prefix concreteFailure.2.1 (i:=0) (by decide)).symm
  obtain ⟨⟨path,ps⟩,sol,_⟩ := Option.map_eq_some_iff.mp doubleReal.2.2.2.2.1
  obtain ⟨f,pick,id⟩ := readParent p 0 (hereBottom p44) sol at0
  exact ⟨path,ps,f,sol,pick,id⟩

#print axioms concreteFailure
#print axioms concreteRead
end R2.GeneralRead
