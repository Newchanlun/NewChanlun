import Binary
set_option linter.unusedSectionVars false
namespace Pick
open Regroup
variable {I K : Type} [DecidableEq I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (m : Market I K)
def live (mode : Mode) {S : Finset I} (t : Regroup.Tree S) := ∃ i∈S, path m mode t i
def packet (S A B : Finset I) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ A⊆S ∧ B⊆S ∧ Disjoint A B ∧ m.rate A=m.rate B ∧ m.rate S≤m.rate A
def obstruction (S : Finset I) := ∃ A B, packet m S A B

theorem nodeLive (mode : Mode) {S : Finset I} (p : Split S) (kids : ∀ B∈p.parts, Regroup.Tree B) :
    live m mode (.node p kids) ↔ ∃ B, ∃ h : B∈p.parts, edge m mode S B ∧ live m mode (kids B h) := by
  constructor
  · rintro ⟨i,_,B,hB,ib,gain,next⟩; exact ⟨B,hB,gain,i,ib,next⟩
  · rintro ⟨B,hB,gain,i,ib,next⟩
    exact ⟨i,(p.proper hB).le ib,B,hB,ib,gain,next⟩

theorem sumEx {S : Finset I} (p : Split S) : (∑ B ∈ p.parts, m.excess B (m.rate S))=0 := by
  have all : p.parts.biUnion id = S := by
    ext i; simp only [Finset.mem_biUnion,id_eq]
    exact ⟨fun ⟨B,hB,hi⟩ => (p.proper hB).le hi,fun hi => p.cover hi⟩
  have eq := Finset.sum_biUnion (t:=id) (f:=fun i => m.weight i * (m.gross i-m.rate S))
    (s:=p.parts) (fun _ ha _ hb hn => p.apart ha hb hn)
  rw [all] at eq
  exact eq.symm.trans (m.exSelf p.inhabited)

theorem flatStop {S : Finset I} (p : Split S) (h : ∀ B∈p.parts, ¬m.rate S<m.rate B) :
    ∀ B∈p.parts, m.rate B=m.rate S := by
  have le (B) (hb : B∈p.parts) : m.excess B (m.rate S) ≤ 0 :=
    ((m.exSigns .weak (p.alive hb) _).1).mp (le_of_not_gt (h B hb))
  intro B hb
  apply le_antisymm (le_of_not_gt (h B hb)); by_contra! lt
  have lt' := (m.exSigns .strict (p.alive hb) _).1.mp lt
  have neg := Finset.sum_neg' le ⟨B,hb,lt'⟩
  rw [sumEx m p] at neg; exact (lt_irrefl _ neg)

theorem weakWinner {S : Finset I} (t : Regroup.Tree S) : live m .weak t := by
  induction t with
  | leaf i => exact ⟨i,Finset.mem_singleton_self _,rfl⟩
  | @node S p kids ih =>
    apply (nodeLive m .weak p kids).mpr
    by_cases gain : ∃ B∈p.parts, m.rate S<m.rate B
    · obtain ⟨B,hB,g⟩ := gain; exact ⟨B,hB,g.le,ih B hB⟩
    · have flat := flatStop m p (fun B hB g => gain ⟨B,hB,g⟩)
      obtain ⟨B,hB⟩ := p.branching.nonempty
      exact ⟨B,hB,(flat B hB).ge,ih B hB⟩

theorem necessity {S : Finset I} (t : Regroup.Tree S) (dead : ¬live m .strict t) : obstruction m S := by
  induction t with
  | leaf i => exact (dead ⟨i,Finset.mem_singleton_self _,rfl⟩).elim
  | @node S p kids ih =>
    by_cases gain : ∃ B∈p.parts, m.rate S<m.rate B
    · obtain ⟨C,hC,g⟩ := gain
      have d : ¬live m .strict (kids C hC) := fun h => dead ((nodeLive m .strict _ _).mpr ⟨C,hC,g,h⟩)
      obtain ⟨A,B,a,b,sa,sb,dis,e,r⟩ := ih C hC d
      exact ⟨A,B,a,b,sa.trans (p.proper hC).le,sb.trans (p.proper hC).le,dis,e,g.le.trans r⟩
    · have flat := flatStop m p (fun B hB g => gain ⟨B,hB,g⟩)
      obtain ⟨A,a,B,b,ne⟩ := p.branching
      exact ⟨A,B,p.alive a,p.alive b,(p.proper a).le,(p.proper b).le,p.apart a b ne,
        (flat A a).trans (flat B b).symm,(flat A a).ge⟩
end Pick
