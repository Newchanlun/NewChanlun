import Cell
import Mathlib.Tactic.IntervalCases
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Center
namespace R2.CanonDeep
set_option linter.unusedSimpArgs false
def Seam (w:Nat→E) (n:Nat) :=
  ∀ i, i+1<n → (w i).2=(w (i+1)).1 ∧ orient (w i) ≠ orient (w (i+1))
theorem orientSub (e:E) (hn:e.1≠e.2) (r:Nat) (hr:r<9) :
    orient (sub e r) = if r%2=0 then orient e else (orient e).flip := by
  rcases lt_or_gt_of_ne hn with he|he
  · interval_cases r <;> simp only [orient,sub,tick,up_lt he] <;> norm_num [he,Dir.flip]
  · interval_cases r <;> simp only [orient,sub,tick,dn_lt he] <;> norm_num [not_lt.mpr he.le,Dir.flip]
theorem sub_neq (e:E) (hn:e.1≠e.2) (r:Nat) (hr:r<9) : (sub e r).1 ≠ (sub e r).2 := by
  have ht : tick r ≠ tick (r+1) := by interval_cases r <;> decide
  have inj : Function.Injective (pt e) := by
    rcases lt_or_gt_of_ne hn with he|he
    · exact (show StrictMono (pt e) from fun _ _ hu=>(up_lt he _ _).mpr hu).injective
    · exact (show StrictAnti (pt e) from fun _ _ hu=>(dn_lt he _ _).mpr hu).injective
  exact fun hh=>ht (inj hh)
theorem strictFine {w:Nat→E} {n:Nat} (hw:∀ i,i<n→(w i).1≠(w i).2) :
    ∀ i,i<9*n→(fine w i).1≠(fine w i).2 := by
  intro i hi
  exact sub_neq _ (hw (i/9) (by omega)) _ (by omega)
theorem seamFine {w:Nat→E} {n:Nat} (hw:∀ i,i<n→(w i).1≠(w i).2) (hs:Seam w n) :
    Seam (fine w) (9*n) := by
  intro j hj
  let i:=j/9
  let r:=j%9
  have hi:i<n := by dsimp [i]; omega
  have hr:r<9 := by dsimp [r]; omega
  have hnow : fine w j = sub (w i) r := rfl
  rw [hnow]
  by_cases he:r=8
  · have hn : j+1=9*(i+1)+0 := by dsimp [i,r] at *; omega
    rw [hn,fine_index _ _ _ (by decide),he]
    obtain ⟨hs',hd⟩:=hs i (by dsimp [i,r] at *; omega)
    constructor
    · simpa [sub,tick] using hs'
    · simpa [orientSub _ (hw i hi) 8 (by decide),orientSub _ (hw (i+1) (by dsimp [i,r] at *; omega)) 0 (by decide)] using hd
  · have hn : j+1=9*i+(r+1) := by dsimp [i,r] at *; omega
    rw [hn,fine_index _ _ _ (by omega)]
    constructor
    · rfl
    · rw [orientSub _ (hw _ hi) _ hr,orientSub _ (hw _ hi) _ (by omega)]
      by_cases hp:r%2=0
      · have hp' : (r+1)%2≠0 := by omega
        simp only [hp,hp',ite_true,ite_false]
        cases orient (w i) <;> decide
      · have hp' : (r+1)%2=0 := by omega
        simp only [hp,hp',ite_true,ite_false]
        cases orient (w i) <;> decide

theorem zigItems (w:Nat→E) (n h:Nat) (hs:Seam w n) :
    ∃ zz:Zigzag ℚ, zz.val.items=items w n h := by
  have alt : (items w n h).IsChain (fun a b=>a.dir≠b.dir) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp [items,seg] at hi ⊢
    exact (hs i hi).2
  refine ⟨⟨⟨items w n h,alt⟩,?_⟩,rfl⟩
  intro p hp
  obtain ⟨j,hj,hp'⟩:=List.getElem_of_mem hp
  have hj' : j+1<n := by
    change j < ((items w n h).zip (items w n h).tail).length at hj
    simp [items] at hj
    omega
  rw [←hp']
  change ((items w n h).zip (items w n h).tail)[j].1.zigEnd = _
  simp only [List.getElem_zip,List.getElem_tail,items,vl_get]
  have endPt (e:E) (i:Nat) : (seg e i h).zigEnd=e.2 := by
    by_cases he:e.1<e.2
    · simp [Seg.zigEnd,seg,orient,he,max_eq_right he.le]
    · simp [Seg.zigEnd,seg,orient,he,min_eq_right (le_of_not_gt he)]
  have startPt (e:E) (i:Nat) : (seg e i h).zigStart=e.1 := by
    by_cases he:e.1<e.2
    · simp [Seg.zigStart,seg,orient,he,min_eq_left he.le]
    · simp [Seg.zigStart,seg,orient,he,max_eq_left (le_of_not_gt he)]
  simpa only [endPt,startPt] using (hs j hj').1

end R2.CanonDeep
