import Phase
import Mathlib.Tactic.FinCases
namespace Multi.Scene
open SectorTree Multi.Patch Multi.Fast
def f : Fin 4 → Tape := ![a₀,b₀,boxTape (32-3/16) (32+2/16),boxTape (32+1/16) (32+2/16)]
def leaf (i : Fin 4) : Tree (Fin 4) ℚ := .leaf i
def pair (r : ℚ) (hr : 0<r) (a b : Tree (Fin 4) ℚ) : Tree (Fin 4) ℚ :=
  .node (n:=1) (fun _ => r) (fun _ => hr) (fun i => if i=0 then a else b)
def left (triple : Bool) := if triple then pair (3/2) (by decide +kernel) (leaf 0) (leaf 1)
  else pair (1/2) (by decide +kernel) (leaf 0) (leaf 1)
def right := pair (1/2) (by decide +kernel) (leaf 2) (leaf 3)
def root (triple : Bool) := pair (1/2) (by decide +kernel) (left triple) right
theorem group (r : ℚ) (hr : 0<r) (a b : Tree (Fin 4) ℚ) (i : Tick) :
    (pair r hr a b).quote f i = r*(a.quote f i)+r*(b.quote f i) := by
  simp [pair,Tree.quote,basket,Fin.sum_univ_two]
set_option maxRecDepth 100000
theorem good (i : Fin 4) : Cone (f i) := by
  fin_cases i <;> apply inside <;> norm_num [near]
theorem allGood (tr : Bool) : Cone ((root tr).quote f) :=
  Criterion.lifted Cone coneClosed f (root tr) (by
    cases tr <;> intro i <;> fin_cases i <;> intro j <;> fin_cases j <;> exact good _)
theorem readRoot (tr : Bool) : br ((root tr).quote f) = if tr then some .separatedUp else some .expansionUp := by
  rw [coneBranch (allGood tr)]
  have at96 (a b : ℚ) : boxTape a b 96 = 32 := val96
  have at180 (a b : ℚ) : boxTape a b 180 = a := rfl
  have at228 (a b : ℚ) : boxTape a b 228 = b := rfl
  cases tr <;> simp only [strict,root,left,right,Bool.false_eq_true,ite_true,ite_false,group]
  all_goals change _ = _
  all_goals norm_num [leaf,Tree.quote,f,a₀,b₀,at96,at180,at228]
end Multi.Scene
