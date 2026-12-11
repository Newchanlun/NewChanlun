module
public import Raw
import Mathlib.Tactic
namespace ConfirmedTick
open Chan.Defs Chan.Defs.Order Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Dynamics
open ChanLab.Tower
open FinClockFrame (rule pivots)
@[expose] public section
theorem zipChain {α : Type} (xs : List α) (rel : α → α → Prop) :
    xs.IsChain rel ↔ ∀ p ∈ xs.zip xs.tail, rel p.1 p.2 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b tail => simpa only [List.isChain_cons_cons,List.tail_cons,List.zip_cons_cons,
        List.mem_cons,forall_eq_or_imp] using and_congr_right (fun _ : rel a b => ih)

def line (a b : ℚ) (i : Nat) := Seg.ofBounds (if a<b then .up else .down)
  ⟨min a b,max a b,(min_le_left ..).trans (le_max_left ..)⟩ ⟨i,i+1,by omega⟩ a b
  ⟨min_le_left ..,le_max_left ..⟩ ⟨min_le_right ..,le_max_right ..⟩

theorem atLine {h : List ℚ} {i : Nat} (hi : i < (segsOfPts h).length) :
    have inside : i+1<h.length := by simpa [segsOfPts] using (show i+1<h.length by
          simp [segsOfPts] at hi; omega)
    (segsOfPts h)[i] = line h[i] h[i+1] i := by
  simp [segsOfPts,line,List.getElem_tail,Seg.ofBounds]

theorem endsLine (a b : ℚ) (i : Nat) :
    (line a b i).zigStart=a ∧ (line a b i).zigEnd=b := by
  by_cases lt : a<b
  · simp [line,Seg.zigStart,Seg.zigEnd,Seg.ofBounds,lt,lt.le]
  · simp [line,Seg.zigStart,Seg.zigEnd,Seg.ofBounds,lt,le_of_not_gt lt]

theorem rawZig (h : List ℚ) (j : Nat) (de : Dense h j) (hj : j<h.length) :
    ∃ z : Zigzag ℚ, z.val.items=segsOfPts (h.take (j+1)) := by
  let ps := h.take (j+1)
  let xs := segsOfPts ps
  have len : ps.length=j+1 := by simp [ps,show j+1 ≤ h.length by omega]
  have xl : xs.length=j := by simp [xs,segsOfPts,len]
  have join (k : Nat) (hk : k+1<xs.length) : xs[k].zigEnd=xs[k+1].zigStart := by
    rw [atLine,atLine,(endsLine ..).2,(endsLine ..).1]
  have alt (k : Nat) (hk : k+1<xs.length) : xs[k].dir≠xs[k+1].dir := by
    rw [atLine,atLine]; change (if ps[k]<ps[k+1] then Dir.up else .down) ≠ (if ps[k+1]<ps[k+1+1] then Dir.up else .down)
    have q := turn de (k:=k) (by omega) hj
    simp only [ps,List.getElem_take]
    rcases q with ⟨a,b⟩|⟨a,b⟩
    · simp [a,not_lt.mpr b.le]
    · simp [not_lt.mpr a.le,b]
  let a : AltSeq ℚ := ⟨xs,List.isChain_iff_getElem.mpr alt⟩
  exact ⟨⟨a,(zipChain xs (fun l r => l.zigEnd=r.zigStart)).mp (List.isChain_iff_getElem.mpr join)⟩,rfl⟩

theorem tickSources {h : List ℚ} {f : DivFrame rule 0 h} (ok : frame? h=some f) :
    ∃ j, Dense h j ∧ j+1<h.length ∧ f.opened=some j ∧
      stage? (h.take (j+1))=some f.stage := by
  have st := (stageOrigin ok).symm
  unfold frame? at ok; dsimp only at ok
  split at ok
  · contradiction
  · rename_i j last
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp (List.mem_of_getLast? last)
    have lag := FrozenReach.rightNeighbor ha; rw [eq] at lag
    split at ok
    · contradiction
    · rename_i dense
      have de : Dense h j := by simpa [Dense] using dense
      split at ok
      · contradiction
      · split at ok
        · split at ok
          · split at ok
            · cases Option.some.inj ok; exact ⟨j,de,lag,rfl,st⟩
            · contradiction
          · contradiction
        · contradiction
end
end ConfirmedTick
