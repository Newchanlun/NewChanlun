import Choose
import Lean.Data.Json
set_option linter.unusedSectionVars false
namespace Pick
open Regroup
variable {I : Type} [LinearOrder I]
/-- Split off the least remaining name at every free slot: an executable binary filler. -/
def comb (S : Finset I) (s : S.Nonempty) : Regroup.Tree S :=
  let i := S.min' s
  let hi := S.min'_mem s
  if h : (S.erase i).Nonempty then
    fork (Finset.singleton_nonempty i) h (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i S))
      (by rw [Finset.singleton_union,Finset.insert_erase hi]) (.leaf i) (comb (S.erase i) h)
  else
    have eq : S={i} := ((Finset.erase_eq_empty_iff S i).mp (Finset.not_nonempty_iff_eq_empty.mp h)).resolve_left s.ne_empty
    eq ▸ Regroup.Tree.leaf i
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hi

theorem singletonBinary {S : Finset I} (t : Regroup.Tree S) {i : I} (e : S={i}) : binary t := by
  cases t with
  | leaf => trivial
  | node p kids =>
    subst S
    obtain ⟨B,hB,ib⟩ := p.cover (Finset.mem_singleton_self i)
    exact False.elim ((p.proper hB).not_ge (Finset.singleton_subset_iff.mpr ib))
theorem combBin (S : Finset I) (s : S.Nonempty) : binary (comb S s) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    rw [comb]; split
    · rename_i h
      apply binaryFork
      · trivial
      · exact ih _ (hn ▸ Finset.card_erase_lt_of_mem (S.min'_mem s)) _ h rfl
    · rename_i h
      obtain ⟨j,rfl⟩ | non := s.exists_eq_singleton_or_nontrivial
      · exact singletonBinary _ rfl
      · obtain ⟨j,hj,ne⟩ := non.exists_ne (S.min' s)
        exact (h ⟨j,Finset.mem_erase.mpr ⟨ne,hj⟩⟩).elim

def ordered {S : Finset I} (p : Split S) : List {B // B∈p.parts} :=
  let ord : LinearOrder {B // B∈p.parts} := LinearOrder.lift' (fun x => x.val.sort (·≤·)) (by
    intro a b e; apply Subtype.ext; simpa only [Finset.sort_toFinset] using congrArg List.toFinset e)
  letI : Std.Total ord.le := ⟨ord.le_total⟩
  letI : IsTrans _ ord.le := ⟨ord.le_trans⟩
  letI : Std.Antisymm ord.le := ⟨ord.le_antisymm⟩
  letI : DecidableRel ord.le := ord.toDecidableLE
  p.parts.attach.sort ord.le
def render (name : I → String) : {S : Finset I} → Regroup.Tree S → Lean.Json
  | _, .leaf i => .str (name i)
  | _, .node p kids => .arr (((ordered p).map (fun b => render name (kids b.val b.property))).toArray)

structure Packed (I : Type) [DecidableEq I] where
  support : Finset I
  tree : Regroup.Tree support
def childAt (C : Finset I) : (xs : List (Packed I)) → C∈xs.map Packed.support → Regroup.Tree C
  | [],h => False.elim (by simp at h)
  | x::xs,h => if e : x.support=C then e ▸ x.tree else
      childAt C xs (by simpa [List.map_cons,Ne.symm e] using h)
def assemble (xs : List (Packed I)) : Except String (Packed I) := do
  let keys := xs.map Packed.support
  if !keys.Nodup then throw "孩子重复"
  let ps := keys.toFinset
  let S := ps.biUnion id
  if hs : S.Nonempty then
    if ha : ∀ B∈ps, B.Nonempty then
      if hp : ∀ B∈ps, B ⊂ S then
        if hd : ∀ A∈ps, ∀ B∈ps, A≠B → Disjoint A B then
          let p : Split S := ⟨hs,ps,fun h => ha _ h,fun h => hp _ h,fun a b => hd _ a _ b,
            fun h => Finset.mem_biUnion.mp h⟩
          return ⟨S,.node p (fun C hc => childAt C xs (List.mem_toFinset.mp hc))⟩
        else throw "孩子叶集相交"
      else throw "有一子层或不是真分叉"
    else throw "空孩子"
  else throw "空组"

def arb {K} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (m : Market I K) (S : Finset I) :
    Option (Regroup.Tree S) := (findPair m S).map fun q => plant m q.property comb
theorem returned {K} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (m : Market I K) (S : Finset I)
    (t : Regroup.Tree S) (h : arb m S=some t) : binary t ∧ ¬live m .strict t := by
  unfold arb at h; cases e : findPair m S with
  | none => simp [e] at h
  | some q =>
    simp only [e,Option.map_some,Option.some.injEq] at h
    subst t; exact ⟨binPlant m q.property comb combBin,deadPlant m q.property comb⟩
end Pick
