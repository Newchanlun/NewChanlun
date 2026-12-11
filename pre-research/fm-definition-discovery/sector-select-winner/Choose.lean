import Kill
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
set_option linter.unusedSectionVars false
namespace Pick
open Regroup
variable {I K : Type} [DecidableEq I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (m : Market I K)
def pass (mde : Mode) (P C : Finset I) := match mde with
  | .strict => decide (m.rate P<m.rate C)
  | .weak => decide (m.rate P≤m.rate C)
theorem passIff (b : Mode) (P C : Finset I) : pass m b P C=true ↔ edge m b P C := by
  cases b <;> simp [pass,edge,Regroup.cmp]
def wins (b : Mode) : {S : Finset I} → Regroup.Tree S → Finset I
  | _, .leaf i => {i}
  | S, .node p kids => p.parts.attach.biUnion fun c =>
    if pass m b S c.val then wins b (kids c.val c.property) else ∅
theorem winSpec (b : Mode) {S : Finset I} (t : Regroup.Tree S) (i : I) :
    i∈wins m b t ↔ i∈S ∧ path m b t i := by
  induction t with
  | leaf j => simp [wins,path,Regroup.Tree.route]
  | @node S p kids ih =>
    rw [wins,Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨C,hC⟩,_,h⟩
      split at h
      · rename_i gain; obtain ⟨ic,route⟩ := (ih C hC).mp h
        exact ⟨(p.proper hC).le ic,C,hC,ic,(passIff m _ _ _).mp gain,route⟩
      · exact (Finset.notMem_empty _ h).elim
    · rintro ⟨_,C,hC,ic,gain,route⟩
      refine ⟨⟨C,hC⟩,Finset.mem_attach _ _,?_⟩
      simpa only [(passIff m _ _ _).mpr gain,ite_true] using (ih C hC).mpr ⟨ic,route⟩
theorem nonemptyWins (b : Mode) {S : Finset I} (t : Regroup.Tree S) : (wins m b t).Nonempty ↔ live m b t := by
  constructor
  · rintro ⟨i,h⟩; exact ⟨i,(winSpec m b t i).mp h⟩
  · rintro ⟨i,h⟩; exact ⟨i,(winSpec m b t i).mpr h⟩

instance packetDec (S A B : Finset I) : Decidable (packet m S A B) := by unfold packet; infer_instance
def partners (S A : Finset I) := (S \ A).powerset.filter (packet m S A)
def firsts (S : Finset I) := S.powerset.filter fun A => (partners m S A).Nonempty
theorem partnersIff (S A B : Finset I) : B∈partners m S A ↔ packet m S A B := by
  rw [partners,Finset.mem_filter]; constructor
  · exact And.right
  · intro o; refine ⟨Finset.mem_powerset.mpr ?_,o⟩
    intro x hx; exact Finset.mem_sdiff.mpr ⟨o.2.2.2.1 hx,fun ha => Finset.disjoint_left.mp o.2.2.2.2.1 ha hx⟩
theorem searched (S : Finset I) : (firsts m S).Nonempty ↔ obstruction m S := by
  constructor
  · rintro ⟨A,hA⟩; obtain ⟨B,hB⟩ := (Finset.mem_filter.mp hA).2
    exact ⟨A,B,(partnersIff m _ _ _).mp hB⟩
  · rintro ⟨A,B,ok⟩
    exact ⟨A,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ok.2.2.1,⟨B,(partnersIff m _ _ _).mpr ok⟩⟩⟩

def firstPart {J : Type} [LinearOrder J] (s : Finset (Finset J)) (h : s.Nonempty) : {B // B∈s} :=
  letI : LinearOrder (Finset J) := LinearOrder.lift' (fun a : Finset J => a.sort (·≤·)) (by
    intro a b e; simpa only [Finset.sort_toFinset] using congrArg List.toFinset e)
  ⟨s.min' h,s.min'_mem h⟩

-- No enumeration of trees. A returned pair carries the original exact certificate.
def findPair {J : Type} [LinearOrder J] (v : Market J K) (S : Finset J) :
    Option {q : Finset J × Finset J // packet v S q.1 q.2} :=
  if h : (firsts v S).Nonempty then
    let A := firstPart _ h
    let B := firstPart _ (Finset.mem_filter.mp A.property).2
    some ⟨(A.val,B.val),(partnersIff v _ _ _).mp B.property⟩
  else none

theorem noneIff {J : Type} [LinearOrder J] (v : Market J K) (S : Finset J) :
    findPair v S=none ↔ ∀ t : Regroup.Tree S, live v .strict t := by
  rw [uniformIff,←searched]; unfold findPair
  split <;> rename_i h <;> simp [h]
end Pick
