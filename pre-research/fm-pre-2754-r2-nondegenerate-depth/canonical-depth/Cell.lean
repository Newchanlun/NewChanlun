import Chan.Proofs.CenterBasics
import Chan.Proofs.TrendTypeBasics
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Center
namespace R2.CanonDeep

variable {α : Type}
abbrev E := ℚ × ℚ
def pt (e : E) (t : ℚ) := e.1 + (e.2-e.1)*t/10
@[simp] theorem pt0 (e:E) : pt e 0 = e.1 := by simp [pt]
@[simp] theorem pt10 (e:E) : pt e 10 = e.2 := by unfold pt; ring
theorem up_lt {e:E} (h:e.1<e.2) (x y:ℚ) : pt e x < pt e y ↔ x<y := by
  simp only [pt,add_lt_add_iff_left,div_lt_div_iff_of_pos_right (by decide : (0:ℚ)<10),mul_lt_mul_iff_right₀ (sub_pos.mpr h)]
theorem dn_lt {e:E} (h:e.2<e.1) (x y:ℚ) : pt e x < pt e y ↔ y<x := by
  simp only [pt,add_lt_add_iff_left,div_lt_div_iff_of_pos_right (by decide : (0:ℚ)<10),mul_lt_mul_left_of_neg (sub_neg.mpr h)]
theorem up_le {e:E} (h:e.1<e.2) (x y:ℚ) : pt e x ≤ pt e y ↔ x≤y :=
  le_iff_le_iff_lt_iff_lt.mpr (up_lt h y x)
theorem dn_le {e:E} (h:e.2<e.1) (x y:ℚ) : pt e x ≤ pt e y ↔ y≤x :=
  le_iff_le_iff_lt_iff_lt.mpr (dn_lt h y x)
theorem up_min {e:E} (h:e.1<e.2) (x y:ℚ) : min (pt e x) (pt e y) = pt e (min x y) :=
  (fun (m:Monotone (pt e)) => m.map_min.symm) (fun _ _ hh => (up_le h _ _).mpr hh)
theorem up_max {e:E} (h:e.1<e.2) (x y:ℚ) : max (pt e x) (pt e y) = pt e (max x y) :=
  (fun (m:Monotone (pt e)) => m.map_max.symm) (fun _ _ hh => (up_le h _ _).mpr hh)
theorem dn_min {e:E} (h:e.2<e.1) (x y:ℚ) : min (pt e x) (pt e y) = pt e (max x y) :=
  (fun (m:Antitone (pt e)) => m.map_max.symm) (fun _ _ hh => (dn_le h _ _).mpr hh)
theorem dn_max {e:E} (h:e.2<e.1) (x y:ℚ) : max (pt e x) (pt e y) = pt e (min x y) :=
  (fun (m:Antitone (pt e)) => m.map_min.symm) (fun _ _ hh => (dn_le h _ _).mpr hh)
def orient (e:E) := if e.1<e.2 then Dir.up else .down
def kind (e:E) := if e.1<e.2 then TrendKind.uptrend else .downtrend
def seg (e:E) (i h : Nat) : Seg ℚ :=
  ⟨orient e, ⟨min e.1 e.2,max e.1 e.2,(min_le_left _ _).trans (le_max_left _ _)⟩,
  ⟨i*h,(i+1)*h,Nat.mul_le_mul_right _ (by omega)⟩,e.1,e.2,
  ⟨min_le_left _ _,le_max_left _ _⟩,⟨min_le_right _ _,le_max_right _ _⟩⟩
def tick : Nat → ℚ
  | 0=>0 | 1=>4 | 2=>1 | 3=>5 | 4=>2 | 5=>7 | 6=>6 | 7=>9 | 8=>8 | _=>10
def sub (e:E) (i:Nat) : E := (pt e (tick i),pt e (tick (i+1)))
def fine (w: Nat→E) (j:Nat) := sub (w (j/9)) (j%9)
theorem fine_index (w:Nat→E) (i r:Nat) (hr:r<9) : fine w (9*i+r) = sub (w i) r := by
  simp [fine,Nat.mul_add_div (by decide : 0<9),Nat.div_eq_of_lt hr,Nat.mod_eq_of_lt hr]

def vlist (n:Nat) (f:Nat→α) : List α := List.ofFn fun i : Fin n => f i
@[simp] theorem vl_len (n) (f:Nat→α) : (vlist n f).length = n := by simp [vlist]
@[simp] theorem vl_get (n) (f:Nat→α) (i:Nat) (h : i<(vlist n f).length) : (vlist n f)[i] = f i := by simp [vlist]
theorem slice {n i len:Nat} {f:Nat→α} (h:i+len≤n) :
    (vlist n f).extract i (i+len) = vlist len (fun j => f (i+j)) := by
  apply List.ext_getElem
  · simp [List.extract]; omega
  · intro j ha hb; simp [List.extract]
def items (w:Nat→E) (n h:Nat) := vlist n fun i => seg (w i) i h
def nine (e:E) (k h : Nat) := vlist 9 fun r => seg (sub e r) (k+r) h
theorem slice9 (w:Nat→E) {i n:Nat} (hi:i<n) (h:Nat) :
    (items (fine w) (9*n) h).extract (9*i) (9*i+9) = nine (w i) (9*i) h := by
  rw [items, slice (by omega)]
  apply List.ext_getElem (by simp [nine])
  intro j hj _
  simp only [vl_len] at hj
  simp [nine, fine_index _ _ _ hj]
end R2.CanonDeep
