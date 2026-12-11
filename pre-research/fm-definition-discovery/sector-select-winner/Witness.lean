import RunTree
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fin.VecNotation
set_option linter.unusedSectionVars false
namespace Pick
open Regroup
variable {I K : Type} [DecidableEq I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
/-- A specified first split cannot force failure if a stronger child exists and
    each child can be filled with a binary subtree admitting a strict winner. -/
theorem completion (m : Market I K) {S : Finset I} (p : Split S)
    (noEq : ∀ B∈p.parts, m.rate B≠m.rate S)
    (fill : ∀ C∈p.parts, ∃ i∈C, C={i} ∨ m.rate C<m.gross i) :
    ∃ kids : ∀ C∈p.parts, Regroup.Tree C, (∀ C h, binary (kids C h)) ∧ live m .strict (.node p kids) := by
  classical
  have someKid (C : Finset I) (hc : C∈p.parts) : ∃ t : Regroup.Tree C, binary t ∧ live m .strict t := by
    obtain ⟨i,ic,e⟩ := fill C hc
    obtain ⟨t,b,path'⟩ := (binaryExists m .strict ic).mpr e
    exact ⟨t,b,i,ic,path'⟩
  choose kids hk using someKid
  refine ⟨kids,fun C h => (hk C h).1,(nodeLive m .strict _ _).mpr ?_⟩
  by_contra! neg
  have zero := flatStop m p (fun C hc g => neg C hc g (hk C hc).2)
  obtain ⟨B,hB⟩ := p.branching.nonempty; exact noEq B hB (zero B hB)

namespace Case
def unit {n : ℕ} (f : Fin n → ℚ) (h : ∀i,0<f i) : Market (Fin n) ℚ :=
  ⟨fun _ => 1,fun _ => 1,f,fun _ => by decide,fun _ => by decide,h⟩
def rot := unit ![6,5,1] (by decide +kernel)
def trap := unit ![8,6,4,1] (by decide +kernel)
def U3 : Finset (Fin 3) := Finset.univ
def U4 : Finset (Fin 4) := Finset.univ
theorem chooseButCannotName :
    (∀ t : Regroup.Tree U3, live rot .strict t) ∧
    ¬∃ i∈U3, ∀ t : Regroup.Tree U3, path rot .strict t i := by
  constructor
  · exact (noneIff rot U3).mp (by decide +kernel)
  · rintro ⟨i,hi,h⟩; have d := (allIff rot .strict hi).mp h
    have no : ∀ j∈U3, ∃ k∈U3, k≠j ∧ rot.rate U3 ≤ rot.gross k := by decide +kernel
    obtain ⟨k,hk,ne,ge⟩ := no i hi
    exact (not_lt_of_ge ge) (d k hk ne)

theorem trapPacket : packet trap U4 {1} {0,2} := by decide +kernel
theorem trapRates : trap.rate {1}=6 ∧ trap.rate {0,2}=6 ∧ trap.rate U4=19/4 := by decide +kernel
theorem twoKill : binary (plant trap trapPacket comb) ∧ ¬live trap .strict (plant trap trapPacket comb) :=
  ⟨binPlant _ _ _ combBin,deadPlant _ _ _⟩
theorem oneCannot (p : Split U4) :
    ∃ kids : ∀ C∈p.parts, Regroup.Tree C, (∀ C h,binary (kids C h)) ∧ live trap .strict (.node p kids) := by
  have no : ∀ C∈U4.powerset, C.Nonempty → C≠U4 → trap.rate C ≠ trap.rate U4 := by decide +kernel
  have can : ∀ C∈U4.powerset, C.Nonempty → ∃ i∈C, C={i} ∨ trap.rate C < trap.gross i := by decide +kernel
  exact completion trap p
    (fun C h => no C (Finset.mem_powerset.mpr (p.proper h).le) (p.alive h) (p.proper h).ne)
    (fun C h => can C (Finset.mem_powerset.mpr (p.proper h).le) (p.alive h))
end Case
end Pick
