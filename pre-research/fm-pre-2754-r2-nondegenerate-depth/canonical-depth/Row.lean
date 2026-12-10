import Coarse
import Tile
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Center
namespace R2.CanonDeep
variable {α β : Type}
def marks (n h:Nat) := vlist (n+1) (fun i=>i*h)
def st (w:Nat→E) (n h:Nat) : Stage ℚ := ⟨items w n h,marks n h⟩
def Strict (w:Nat→E) (n:Nat) := ∀ i, i<n → (w i).1 ≠ (w i).2
theorem bound_idx {i n h:Nat} (hh:0<h) (hi:i≤n) : (marks n h).idxOf (i*h)=i := by
  have hn : (marks n h).Nodup := by
    apply List.nodup_ofFn.mpr
    intro a b he
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_right hh he
  have hlen : i<(marks n h).length := by simp [marks]; omega
  simpa [marks] using hn.idxOf_getElem i hlen
theorem marks_mem {i n h:Nat} (hi:i≤n) : i*h ∈ marks n h := by
  simpa [marks] using (List.getElem_mem (l:=marks n h) (n:=i) (by simp [marks]; omega))
theorem consecutive (n h:Nat) : (marks n h).zip (marks n h).tail =
    vlist n (fun i => (i*h,i*h+h)) := by
  apply List.ext_getElem
  · simp [marks]
  · intro i _ _; simp [marks,List.getElem_tail,Nat.add_mul]
theorem vl_succ (n:Nat) (f:Nat→α) :
    vlist (n+1) f = f 0 :: vlist n (fun j=>f (j+1)) := by
  unfold vlist
  rw [List.ofFn_succ]
  rfl
theorem vl_mapM (n:Nat) (f:Nat→α) (g:Nat→β) (p:α→Option β)
    (H:∀ i,i<n→p (f i)=some (g i)) :
    (vlist n f).mapM p = some (vlist n g) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [vl_succ,vl_succ (f:=g),List.mapM_cons,H 0 (by omega),
      ih (fun j=>f (j+1)) (fun j=>g (j+1)) (fun j hj=>H _ (by omega))]
    rfl

theorem ascendRow (w:Nat→E) {n h:Nat} (hn:0<n) (hh:0<h) (hw:Strict w n) :
   (st (fine w) (9*n) h).ascend .firstSegment (marks n (9*h)) =
    some (marks n 9,st w n (9*h)) := by
  have hmem : (marks n (9*h)).all (fun j => (marks (9*n) h).contains j) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
    simp [marks] at hj ⊢
    rw [show j*(9*h) = (9*j)*h by ring]
    exact marks_mem (by omega)
  have hlocal : (marks n (9*h)).map (fun j => (marks (9*n) h).idxOf j) = marks n 9 := by
    apply List.ext_getElem (by simp [marks])
    intro i hi _
    simp only [List.length_map,marks,vl_len] at hi
    simp only [List.getElem_map,marks,vl_get]
    rw [show i*(9*h) = (i*9)*h by ring]
    exact bound_idx hh (by omega)
  unfold Stage.ascend
  change (do
    if (marks n (9*h)).length < 2 || !(marks n (9*h)).all (fun j => (marks (9*n) h).contains j) then none else
      let lc := (marks n (9*h)).map (fun j => (marks (9*n) h).idxOf j)
      let blocks ← (lc.zip lc.tail).mapM fun (p : Nat × Nat) => BlockRule.coarsen (items (fine w) (9*n) h) p.1 p.2 .firstSegment
      some (lc,(⟨blocks,marks n (9*h)⟩ : Stage ℚ))) = _
  have hlen : ¬(marks n (9*h)).length < 2 := by simp [marks]; omega
  simp only [hlen,decide_false,hmem,Bool.not_true,Bool.false_or,Bool.false_eq_true,ite_false,hlocal,consecutive]
  have hfun (i:Nat) (hi:i<n) :
      BlockRule.coarsen (items (fine w) (9*n) h) (i*9) (i*9+9) .firstSegment
        = some (seg (w i) i (9*h)) := by
    rw [Nat.mul_comm i 9]
    exact coarsenCell (hw i hi) (by simp [items]; omega) (slice9 w hi h)
  rw [vl_mapM n _ (fun i=>seg (w i) i (9*h)) _ hfun]
  rfl

theorem certifiedRow (w:Nat→E) {n h:Nat} (hw:Strict w n) (i:Nat) (hi:i<n) :
    ∃ b:Finished (st (fine w) (9*n) h).items,
     b.first=9*i ∧ b.stop=9*i+9 ∧ classifyTrend b=some (kind (w i)) :=
  certifiedCell (hw i hi) (by change _ ≤ (items _ _ _).length; simp [items]; omega) (slice9 w hi h)
#print axioms ascendRow
#print axioms certifiedRow
end R2.CanonDeep
