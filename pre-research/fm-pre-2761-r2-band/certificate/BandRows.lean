import BandLocal
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.SmallModelSegs Chan.Proofs.InterfaceLaws Chan.Proofs.CanonicalTower ChanLab.Tower R2.CanonDeep R2.RowZero
namespace R2.BandCert
theorem rankConfirm {A B : Type} [LinearOrder A] [LinearOrder B] (x:Zigzag A) (ys:List (Seg B))
 (h:AgreeOn (Band 19) x.val.items ys) (p:List Nat) (i j:Nat) :
 (carryScore prm x.val.items p i j,rule.confirmed 0 x.val.items p i j)=
 (carryScore prm ys p i j,rule.confirmed 0 ys p i j) := by
 obtain ⟨ha,hz⟩:=zigTransfer h (by decide) x.val.alternating x.2
 let y:Zigzag B:=⟨⟨ys,ha⟩,hz⟩
 by_cases hr:i≤j ∧ j≤x.val.items.length ∧ j-i≤19
 · obtain ⟨hi,hj,h19⟩:=hr
   rw [localPair _ _ _ _ hi hj h19,localPair _ _ _ _ hi (h.1 ▸ hj) h19]
   obtain ⟨m,_,cs,⟨f,hf⟩,⟨g,hg⟩⟩:=common_seg_model.mp (winType h i 20 (by decide))
   rw [←hf,←hg,carryScore_mapEmb,carryScore_mapEmb,(carryNine_orderInvariant prm 0 cs f [] 0 (j-i)).2,
       (carryNine_orderInvariant prm 0 cs g [] 0 (j-i)).2]
 · have hy : ¬(i≤j ∧ j≤y.val.items.length ∧ j-i≤19):=by simpa [y,←h.1] using hr
   exact (outside x p i j hr).trans (outside y p i j hy).symm

theorem walkRowOfEq {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule} (k : Nat) (xs : List (Seg A)) (ys : List (Seg B)) (hl : xs.length=ys.length)
    (hrank : ∀ past i j, r.rank k ys past i j = r.rank k xs past i j)
    (past : List Nat) (i : Nat) :
    walkRow r k ys past i = walkRow r k xs past i := by
  have hends : ∀ p a, r.ends k ys p a = r.ends k xs p a := by
    intro p a
    unfold BlockRule.ends
    simp only [hl.symm, hrank]
  have hpref : ∀ p a b, r.preferred k ys p a b = r.preferred k xs p a b := by
    intro p a b
    unfold BlockRule.preferred
    simp only [hrank, hl.symm, hends]
  have hwin : ∀ p a, winners r k ys p a = winners r k xs p a := by
    intro p a
    unfold winners
    simp only [hends, hpref]
  rw [walkRow, walkRow]
  split
  · rename_i j hj
    have hj' : winners r k xs past i = [j] := (hwin past i).symm.trans hj
    obtain ⟨_, hm⟩ := winner_mem r k xs hj'
    obtain ⟨hij, hjlen, _⟩ := mem_ends r k xs hm
    split
    · rename_i j' hj2
      rw [hj'] at hj2
      simp only [List.cons.injEq, and_true] at hj2
      subst hj2
      exact congrArg (j :: ·) (walkRowOfEq k xs ys hl hrank (i :: past) j)
    · rename_i hne
      exact False.elim (hne j hj')
  · rename_i hne
    split
    · rename_i j' hj2
      exact False.elim (hne j' ((hwin past i).trans hj2))
    · rfl
termination_by xs.length - i

theorem confirmedWalkOfEq {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule} (k : Nat) (xs : List (Seg A)) (ys : List (Seg B)) (hl : xs.length=ys.length)
    (hrank : ∀ past i j, r.rank k ys past i j = r.rank k xs past i j)
    (hconf : ∀ past i j, r.confirmed k ys past i j = r.confirmed k xs past i j)
    (past : List Nat) (i : Nat) :
    confirmedWalk r k ys past i = confirmedWalk r k xs past i := by
  have hends : ∀ p a, r.ends k ys p a = r.ends k xs p a := by
    intro p a
    unfold BlockRule.ends
    simp only [hl.symm, hrank]
  have hpref : ∀ p a b, r.preferred k ys p a b = r.preferred k xs p a b := by
    intro p a b
    unfold BlockRule.preferred
    simp only [hrank, hl.symm, hends]
  have hwin : ∀ p a, winners r k ys p a = winners r k xs p a := by
    intro p a
    unfold winners
    simp only [hends, hpref]
  rw [confirmedWalk]
  split
  · rename_i j hj
    have hj' : winners r k xs past i = [j] := (hwin past i).symm.trans hj
    obtain ⟨_, hm⟩ := winner_mem r k xs hj'
    obtain ⟨hij, hjlen, _⟩ := mem_ends r k xs hm
    rw [hconf past i j]
    by_cases hc : r.confirmed k xs past i j = true
    · simp only [hc, ↓reduceIte]
      conv_rhs => rw [confirmedWalk]
      split
      · rename_i j' hj2
        rw [hj'] at hj2
        simp only [List.cons.injEq, and_true] at hj2
        subst hj2
        simp only [hc, ↓reduceIte]
        exact congrArg (j :: ·) (confirmedWalkOfEq k xs ys hl hrank hconf (i :: past) j)
      · rename_i hne
        exact False.elim (hne j hj')
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      conv_rhs => rw [confirmedWalk]
      split
      · rename_i j' hj2
        rw [hj'] at hj2
        simp only [List.cons.injEq, and_true] at hj2
        subst hj2
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
      · rfl
  · rename_i hne
    conv_rhs => rw [confirmedWalk]
    split
    · rename_i j' hj2
      exact False.elim (hne j' ((hwin past i).trans hj2))
    · rfl
termination_by xs.length - i

theorem band19_rows {A B : Type} [LinearOrder A] [LinearOrder B] (xs : Zigzag A) (ys : List (Seg B))
 (h : AgreeOn (Band 19) xs.val.items ys) :
 (∀ k past i, walkRow rule k xs.val.items past i=walkRow rule k ys past i) ∧
 ∀ k, confirmedRow rule k xs.val.items = confirmedRow rule k ys := by
 have rk (k p i j) : rule.rank k ys p i j=rule.rank k xs.val.items p i j :=
   (congrArg Prod.fst (rankConfirm xs ys h p i j)).symm
 have cf (k p i j) : rule.confirmed k ys p i j=rule.confirmed k xs.val.items p i j :=
   (congrArg Prod.snd (rankConfirm xs ys h p i j)).symm
 exact ⟨fun k p i=>(walkRowOfEq k _ _ h.1 (rk k) p i).symm,
   fun k=>(confirmedWalkOfEq k _ _ h.1 (rk k) (cf k) [] 0).symm⟩
#print axioms band19_rows
end R2.BandCert
