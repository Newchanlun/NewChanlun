import Motifs
namespace KernelBridge
set_option linter.unusedSimpArgs false
open Cross Causal Reach Chan.Defs Chan.Defs.Alt Chan.Defs.Level ChanLab.Tower
def idx (k t : Nat) := 18+10*k+9*t
def down (t : Nat) := t%2 == 0
def stairs (k : Nat) := (List.range k).map (fun h => stair (idx h 0) (price h))
def flats (k t : Nat) := (List.range t).map (fun h => flat (idx k h) (price k) (down h))
def groups (k t : Nat) := ([warm,jump] ++ stairs k) ++ flats k t
def stairQs (k : Nat) := (List.range k).flatMap (fun h => step10 (price h))
def flatQs (k t : Nat) := (List.range t).flatMap (fun h => flat9 (price k) (down h))
def stem0 (k : Nat) := feed boot (stairQs k)
def stem (k t : Nat) := feed (stem0 k) (flatQs k t)
def look (k t : Nat) := if down t then price k-1 else price k+1

theorem tape_eq (k t : Nat) : tape k t = push (stem k t) (look k t) := by
  have hws : 4 ≤ (warm9++leap9).length := by decide
  have hw : warm9.length = 10 := rfl
  change feed initial (((((warm9++leap9)++stairQs k)++flatQs k t)++[look k t]).drop 4) = _
  rw [List.drop_append_of_le_length (by simp; omega : 4 ≤ (((warm9++leap9)++stairQs k)++flatQs k t).length),
      List.drop_append_of_le_length (by simp; omega : 4 ≤ ((warm9++leap9)++stairQs k).length),
      List.drop_append_of_le_length hws]
  simp only [feed_append,stem,stem0,boot]
  rfl

private theorem full_app (a b : List Group) : full (a++b) = full a++full b := by simp [full]

private theorem startHeld (k : Nat) :
    Held (stem0 k) (full ([warm,jump]++stairs k)) (idx k 0) false (price k) := by
  induction k with
  | zero => simpa [stem0,stairQs,feed,stairs,full,idx,price] using boot_held
  | succ k ih =>
    have step := stair_move (idx k 0) (price k) ih
    have e : idx (k+1) 0=idx k 0+10 := by unfold idx;omega
    have p : price (k+1)=price k+4 := by simp [price];linarith
    simpa only [stem0,stairQs,stairs,List.range_succ,List.flatMap_append,List.map_append,
      List.map_singleton,List.flatMap_singleton,List.append_assoc,feed_append,e,p,full_app,
      full,List.flatMap_singleton] using step

theorem toggle (t : Nat) : down (t+1) = !down t := by
  by_cases h : t%2=0
  · simp [down,h,show (t+1)%2≠0 by omega]
  · simp [down,h,show (t+1)%2=0 by omega]

theorem completeHeld (k t : Nat) :
    Held (stem k t) (full (groups k t)) (idx k t) (!(down t)) (price k) := by
  induction t with
  | zero => simpa [stem,flatQs,feed,groups,flats,down] using startHeld k
  | succ t ih =>
    have step := flat_move (idx k t) (price k) (down t) ih
    have e : idx k (t+1) = idx k t+9 := by unfold idx;omega
    simpa only [stem,flatQs,groups,flats,List.range_succ,List.flatMap_append,List.map_append,
      List.map_singleton,List.flatMap_singleton,List.append_assoc,feed_append,e,toggle,Bool.not_not,
      full_app,full,List.flatMap_singleton] using step

theorem raw_base (k t : Nat) :
    ∃ base, alt? (tape k t) = some base ∧ base.items = full (groups k t) := by
  rw [tape_eq]
  apply unpack (completeHeld k t)
  cases e : down t <;> simp [rising,look,e]

theorem groupsFit (k t : Nat) : ∀ g ∈ groups k t, Fits g := by
  intro g hg
  simp only [groups,stairs,flats,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_map] at hg
  rcases hg with ((rfl|rfl)|⟨h,_,rfl⟩)|⟨h,_,rfl⟩
  · exact warm_ok
  · exact jump_ok
  · apply stair_ok
  · apply flat_ok

theorem count (k t : Nat) : (groups k t).length=2+k+t := by simp [groups,stairs,flats];omega
theorem flds {k t : Nat} {xs : List S} (h : xs.map val = (groups k t).map Group.band) :
    Bands xs k t := by
  have len := congrArg List.length h
  simp only [List.length_map,count] at len
  refine ⟨len,?_⟩
  intro i hi
  have ltg : i < (groups k t).length := by rw [count];omega
  have eq := List.ext_getElem_iff.mp h
  have v := eq.2 i (by simp;exact hi) (by simp;exact ltg)
  simp only [List.getElem_map] at v
  change val _ = _
  rw [v]
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i =>
      by_cases lt : i<k
      · simp [groups,stairs,flats,band,lt,List.getElem_append_left,List.getElem_append_right,
          show 2+(stairs k).length=2+k by simp [stairs], stair, List.getElem_map]
      · have hh : (stairs k).length ≤ i := by simp [stairs];omega
        change ((stairs k ++ flats k t)[i]'(by simp [stairs,flats]; omega)).band = _
        rw [List.getElem_append_right hh]
        simp [flats,flat,band,lt]
end KernelBridge
