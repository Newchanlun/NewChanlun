module

public import ChanLab.Proved.Fin.Regroup.Market
public import Mathlib.Data.Finset.Lattice.Fold

/-! 根及孩子均用实际成分集合索引；分割证据阻止漏股、重复持股和一子层。 -/

@[expose] public section

namespace ChanLab.Fin.Regroup
variable {I : Type} [DecidableEq I]
/-- 每个孩子都是非空真子集；孩子两两不交，且覆盖父组。 -/
structure Split (S : Finset I) where
  inhabited : S.Nonempty
  parts : Finset (Finset I)
  alive : ∀ {B}, B∈parts → B.Nonempty
  proper : ∀ {B}, B∈parts → B ⊂ S
  apart : ∀ {A B}, A∈parts → B∈parts → A≠B → Disjoint A B
  cover : ∀ {i}, i∈S → ∃ B∈parts, i∈B
namespace Split
theorem unique {S : Finset I} (p : Split S) {i : I} {A B : Finset I} (a : A∈p.parts)
    (b : B∈p.parts) (ia : i∈A) (ib : i∈B) : A=B := by
  by_contra ne; exact Finset.disjoint_left.mp (p.apart a b ne) ia ib
omit [DecidableEq I] in
theorem branching {S : Finset I} (p : Split S) : p.parts.Nontrivial := by
  obtain ⟨i,hi⟩ := p.inhabited
  obtain ⟨B,hB,_⟩ := p.cover hi
  obtain ⟨j,hj,jb⟩ := (Finset.ssubset_iff_of_subset (p.proper hB).le).mp (p.proper hB)
  obtain ⟨C,hC,jc⟩ := p.cover hj
  exact ⟨B,hB,C,hC,fun e => jb (e ▸ jc)⟩
omit [DecidableEq I] in
theorem properOne {S : Finset I} (hs : S.Nontrivial) {i : I} (hi : i∈S) : {i} ⊂ S := by
  have sub : ({i}:Finset I) ⊆ S := Finset.singleton_subset_iff.mpr hi
  obtain ⟨j,hj,ne⟩ := hs.exists_ne i
  exact (Finset.ssubset_iff_of_subset sub).mpr ⟨j,hj,by simpa using ne⟩
def singles {S : Finset I} (hs : S.Nontrivial) : Split S where
  inhabited := hs.nonempty
  parts := S.image fun i => ({i} : Finset I)
  alive h := by obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h; exact Finset.singleton_nonempty _
  proper h := by obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h; exact properOne hs hi
  apart a b ne := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp a
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp b
    simpa using (show i≠j from fun e => ne (e ▸ rfl))
  cover {i} hi := ⟨{i},Finset.mem_image.mpr ⟨i,hi,rfl⟩,Finset.mem_singleton_self _⟩
def peel {S : Finset I} {i j : I} (hi : i∈S) (hj : j∈S) (ne : i≠j) : Split S where
  inhabited := ⟨i,hi⟩
  parts := {S.erase j,{j}}
  alive h := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl; exacts [⟨i,Finset.mem_erase.mpr ⟨ne,hi⟩⟩,Finset.singleton_nonempty _]
  proper h := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl; exacts [Finset.erase_ssubset hj,properOne ⟨i,hi,j,hj,ne⟩ hj]
  apart a b n := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at a b
    rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> simp_all
  cover {k} hk := by
    by_cases e : k=j
    · exact ⟨{j},by simp,by simpa⟩
    · exact ⟨S.erase j,by simp,Finset.mem_erase.mpr ⟨e,hk⟩⟩
end Split

inductive Tree : Finset I → Type where
  | leaf (i : I) : Tree {i}
  | node {S : Finset I} (p : Split S) (kids : ∀ B∈p.parts, Tree B) : Tree S
namespace Tree
noncomputable def star {S : Finset I} (hs : S.Nontrivial) : Tree S :=
  .node (Split.singles hs) fun _ h => by
    have e := Finset.mem_image.mp h
    exact e.choose_spec.2 ▸ Tree.leaf e.choose
noncomputable def flat {S : Finset I} (h : S.Nonempty) : Tree S := by
  classical
  by_cases t : S.Nontrivial
  · exact star t
  · have e := h.exists_eq_singleton_or_nontrivial.resolve_right t
    exact e.choose_spec ▸ Tree.leaf e.choose
noncomputable def peelTree {S : Finset I} {i j : I} (hi : i∈S) (hj : j∈S) (ne : i≠j) : Tree S :=
  let p := Split.peel hi hj ne
  .node p (fun _ h => flat (p.alive h))

/-- 沿包含指定股票的唯一孩子下行，每条边都独立检验。 -/
def route (ok : Finset I → Finset I → Prop) (i : I) : {S : Finset I} → Tree S → Prop
  | _, .leaf j => i=j
  | S, .node p kids => ∃ B, ∃ h : B∈p.parts, i∈B ∧ ok S B ∧ route ok i (kids B h)
omit [DecidableEq I] in
theorem singleRoute (ok : Finset I → Finset I → Prop) {S : Finset I} (t : Tree S) {i : I}
    (e : S={i}) : route ok i t := by
  cases t with
  | leaf j => simpa only [route,Finset.singleton_inj,eq_comm] using e
  | node p kids =>
    subst S
    obtain ⟨B,hB,hi⟩ := p.cover (Finset.mem_singleton_self i)
    exact False.elim ((p.proper hB).not_ge (Finset.singleton_subset_iff.mpr hi))
theorem starRoute (ok : Finset I → Finset I → Prop) {S : Finset I} {i : I} (hs : S.Nontrivial) (hi : i∈S) :
    route ok i (star hs) ↔ ok S {i} := by
  constructor
  · rintro ⟨B,hB,hI,test,_⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hB
    obtain rfl := Finset.mem_singleton.mp hI
    exact test
  · intro test
    unfold star
    exact ⟨{i},Finset.mem_image.mpr ⟨i,hi,rfl⟩,Finset.mem_singleton_self _,test,singleRoute _ _ rfl⟩
end Tree
end ChanLab.Fin.Regroup
