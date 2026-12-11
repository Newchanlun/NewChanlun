import Family
namespace KernelBridge
open Cross Reach Chan.Defs Chan.Defs.Alt Chan.Defs.Level ChanLab.Tower

private theorem ends_join (i : Nat) (a b : List Group) :
    ends i (a++b) = ends i a ++ ends (i+(full a).length) b := by
  induction a generalizing i with
  | nil => simp [full,ends]
  | cons g a ih => simp [full,ends,ih,Nat.add_assoc]

private theorem uniform (i d : Nat) (gs : List Group) (h : ∀ g∈gs, g.leaves.length=d) :
    (full gs).length=d*gs.length ∧
    ends i gs = (List.range gs.length).map (fun n => i+d*(n+1)) := by
  induction gs generalizing i with
  | nil => simp [full,ends]
  | cons g gs ih =>
    have hg:=h g (by simp)
    obtain ⟨len,row⟩ := ih (i+d) (fun a ha => h a (by simp [ha]))
    constructor
    · change (g.leaves++full gs).length = d*(gs.length+1)
      rw [List.length_append,hg,len,Nat.mul_add];omega
    · change (i+g.leaves.length) :: ends (i+g.leaves.length) gs = _
      rw [hg,row,List.length_cons,List.range_succ_eq_map]
      simp [Function.comp_def,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem us (k : Nat) : ∀ g∈stairs k, g.leaves.length=10 := by
  intro g hg
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp hg
  rfl
private theorem uf (k t : Nat) : ∀ g∈flats k t, g.leaves.length=9 := by
  intro g hg
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp hg
  cases e : down n <;> simp [flat,flat9,draw]

theorem cuts_formula (k t : Nat) : ends 0 (groups k t) = stops k t := by
  have len : (full [warm,jump]).length=18 := rfl
  have r : ends 0 [warm,jump]=[9,18] := rfl
  have ⟨sl,sr⟩ := uniform 18 10 (stairs k) (us k)
  have ⟨_,fr⟩ := uniform (18+10*k) 9 (flats k t) (uf k t)
  have sc : (stairs k).length=k := by simp [stairs]
  have fc : (flats k t).length=t := by simp [flats]
  rw [groups,ends_join,ends_join,r,len,Nat.zero_add,sr]
  have sum : (full ([warm,jump]++stairs k)).length = 18+10*k := by
    change (([warm,jump]++stairs k).flatMap Group.leaves).length=_
    rw [List.flatMap_append,List.length_append]
    change (full [warm,jump]).length + (full (stairs k)).length=_
    rw [len,sl,sc]
  rw [sum,Nat.zero_add,fr,sc,fc]
  rfl
end KernelBridge
