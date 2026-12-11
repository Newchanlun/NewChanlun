import NDRow
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower ChanLab.Tower
open R2.CanonDeep R2.Nested R2.Directional R2.WholeDeep
namespace R2.ND
theorem ascend21 (t k:Nat) {n h:Nat} (hn:0<n) (hh:0<h) :
   (st (spine t) (21*n) h).ascend .firstSegment (marks n (21*h)) =
    some (marks n 21,st (spine (t+1)) n (21*h)) := by
  have hmem : (marks n (21*h)).all (fun j => (marks (21*n) h).contains j) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
    simp [marks] at hj ⊢
    rw [show j*(21*h) = (21*j)*h by ring]
    exact marks_mem (by omega)
  have hlocal : (marks n (21*h)).map (fun j => (marks (21*n) h).idxOf j) = marks n 21 := by
    apply List.ext_getElem (by simp [marks])
    intro i hi _
    simp only [List.length_map,marks,vl_len] at hi
    simp only [List.getElem_map,marks,vl_get]
    rw [show i*(21*h) = (i*21)*h by ring]
    exact bound_idx hh (by omega)
  unfold Stage.ascend
  change (do
    if (marks n (21*h)).length < 2 || !(marks n (21*h)).all (fun j => (marks (21*n) h).contains j) then none else
      let lc := (marks n (21*h)).map (fun j => (marks (21*n) h).idxOf j)
      let blocks ← (lc.zip lc.tail).mapM fun (p : Nat × Nat) => BlockRule.coarsen (items (spine t) (21*n) h) p.1 p.2 .firstSegment
      some (lc,(⟨blocks,marks n (21*h)⟩ : Stage ℚ))) = _
  have hlen : ¬(marks n (21*h)).length < 2 := by simp [marks]; omega
  simp only [hlen,decide_false,hmem,Bool.not_true,Bool.false_or,Bool.false_eq_true,ite_false,hlocal,consecutive]
  have hfun (i:Nat) (hi:i<n) :
      BlockRule.coarsen (items (spine t) (21*n) h) (i*21) (i*21+21) .firstSegment
        = some (seg (spine (t+1) i) i (21*h)) := by
    rw [Nat.mul_comm i 21]
    exact (cellData t n h i k hi hh).2.2
  rw [vl_mapM n _ (fun i=>seg (spine (t+1) i) i (21*h)) _ hfun]
  rfl


theorem rise21 (t k n h:Nat) (hn:0<n) (hh:0<h):
 rise k (st (spine t) (21*n) h)=some (st (spine (t+1)) n (21*h)) :=by
 let s:=st (spine t) (21*n) h
 obtain ⟨_,ps,_,actual,coords,_⟩:=(signedRow t n h k hh hn).ledger
 apply riseFrom s _ k _ _ _ _ ps actual coords _ (ascend21 t k hn hh)
 apply List.ext_getElem (by simp [marks])
 intro i hi _
 simp only [List.length_map,marks,vl_len] at hi
 have fit:i*21<(marks (21*n) h).length:=by simp [marks];omega
 simp only [List.getElem_map,marks,vl_get]
 change ((marks (21*n) h)[i*21]?).getD 0=i*(21*h)
 rw [List.getElem?_eq_getElem fit];simp only [Option.getD_some,marks,vl_get]
 ring
#print axioms rise21
end R2.ND
