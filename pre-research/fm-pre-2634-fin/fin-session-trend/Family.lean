module
public import Result
import Mathlib.Tactic
namespace SessionResult
open SessionRead NewClockTree
@[expose] public section
def dlo : ℚ := 120+11/100
def dhi : ℚ := 120+13/100

theorem nearInvariant (D : ℚ) : claim D 17 = claim 120 17 := by
  funext w
  unfold claim stock
  split
  · rename_i h
    have a : w.val ≠ 18 := by change w.val < 17 at h; omega
    have b : w.val+1 ≠ 18 := by change w.val < 17 at h; omega
    simp [frozen,live,a,b]
  · rfl

theorem terminalTilt (D : ℚ) (lo : 120 ≤ D) (w : Leaf) :
   claim D 18 w = claim 120 18 w + (if w=18 then D-120 else 0) := by
  by_cases e : w=18
  · subst w; change max (122+D-2) 0 = max (122+120-2:ℚ) 0 + (if (18:Leaf)=18 then D-120 else 0)
    rw [max_eq_left (by linarith)]; norm_num; ring
  · by_cases z : w=17
    · subst w; change max ((2*122-(122+D))-2) 0 = _
      rw [max_eq_right (by linarith)]; simp [e]; decide +kernel
    · have a : w.val < 17 := by simp only [Fin.ext_iff] at e z; omega
      have a1 : w.val ≠ 18 := by omega
      have a2 : w.val+1 ≠ 18 := by omega
      simp [claim,stock,frozen,live,e,show w.val < 18 by omega,a1,a2]

theorem spinePrice (D : ℚ) (lo : 120 ≤ D) (t : Time) :
    call D 18 t 18 = call 120 18 t 18 + weight 18*(D-120)/amount t := by
  have id (w : Leaf) :
      (if t.val≤w.val then weight w*claim D 18 w else 0) =
      (if t.val≤w.val then weight w*claim 120 18 w else 0)+
      (if w=18 then weight w*(D-120) else 0) := by
    rw [terminalTilt D lo]; by_cases e : w=18
    · subst w; have le : t.val ≤ 18 := by omega
      simp [le,mul_add]
    · simp [e]
  have q : ¬ (18:Leaf).val < t.val := by change ¬ 18 < t.val; omega
  simp only [call,price,ite_eq_right q,tail]
  simp_rw [id,Finset.sum_add_distrib]; simp [add_div]

theorem rawThreshold (D : ℚ) (lo : 120 ≤ D) :
    let B := call D 18 6 18-call D 18 7 18
    let C := call D 18 14 18-call D 18 15 18
    B = 20-(D-120)/4096 ∧ C=5001/250-(D-120)/16 ∧
      (C < B ↔ 2048/31875 < D-120) := by
  simp only [spinePrice D lo]
  have p : call 120 18 6 18=148 ∧ call 120 18 7 18=128 ∧
    call 120 18 14 18=120006/1000 ∧ call 120 18 15 18=100002/1000 := by decide +kernel
  rw [p.1,p.2.1,p.2.2.1,p.2.2.2]
  refine ⟨?_,?_,?_⟩
  · norm_num [weight,amount,Fin.isValue,Fin.val_ofNat]; ring
  · norm_num [weight,amount,Fin.isValue,Fin.val_ofNat]; ring
  · norm_num [weight,amount,Fin.isValue,Fin.val_ofNat]; constructor <;> intro h <;> linarith

theorem quarterBand (D : ℚ) (a : dlo ≤ D) (b : D ≤ dhi) :
    (tape D 17 18).take 16=N ∧ (tape D 18 18).take 16=L := by
  have e : tape D 17 18=tape 120 17 18 := by unfold tape raw call; rw [nearInvariant D]
  refine ⟨e ▸ noKink.1, ?_⟩
  have low : 120 ≤ dlo := by decide +kernel
  have monotone (t : Time) {X Y : ℚ} (hx : 120 ≤ X) (hxy : X≤Y) :
      quote (call X 18 t 18) ≤ quote (call Y 18 t 18) := by
    rw [spinePrice X hx,spinePrice Y (hx.trans hxy)]
    have k := (fullMass.1 (18:Leaf)).le
    have v : 0 ≤ amount t := by unfold amount; positivity
    unfold quote; exact_mod_cast Int.floor_le_floor (by gcongr)
  have lowRow : (tape dlo 18 18).take 16=L := by decide +kernel
  have highRow : (tape dhi 18 18).take 16=L := by decide +kernel
  have get (X : ℚ) (i : Fin 16) :
      ((tape X 18 18).take 16)[i.val]?=some (quote (call X 18 ⟨i.val,by omega⟩ 18)) := by
    simp only [tape,raw,List.getElem?_take,List.getElem?_map,List.getElem?_ofFn, i.isLt, dite_true,
      show i.val < 19 by omega,Option.map_some,ite_true]
  apply List.ext_getElem?; intro i
  by_cases bounds : i < 16
  · let t : Time := ⟨i,by omega⟩
    have xx := get D ⟨i,bounds⟩
    rw [xx, ←lowRow, get dlo ⟨i,bounds⟩]; congr 1
    have eq := congrArg (fun (h : List ℚ) => h[i]?) (lowRow.trans highRow.symm)
    rw [get dlo ⟨i,bounds⟩,get dhi ⟨i,bounds⟩] at eq
    exact le_antisymm ((monotone t (low.trans a) b).trans (Option.some.inj eq).ge) (monotone t low a)
  · rw [←lowRow]; simp [bounds]

end
end SessionResult
