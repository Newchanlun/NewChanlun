module

public import ChanLab.Proved.Fin.Regroup.Obstruction
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Powerset

/-! 逐边选出实际名字；按非空不交组对搜索，对成功与失败分别给出可消费结果。 -/

@[expose] public section

namespace ChanLab.Fin.Regroup
variable {I K : Type} [DecidableEq I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (m : Market I K)
def pass (mde : Mode) (P C : Finset I) := match mde with
  | .strict => decide (m.rate P<m.rate C)
  | .weak => decide (m.rate P≤m.rate C)
omit [DecidableEq I] [IsStrictOrderedRing K] in
theorem passIff (b : Mode) (P C : Finset I) : pass m b P C=true ↔ edge m b P C := by
  cases b <;> simp [pass,edge,Regroup.cmp]
def wins (b : Mode) : {S : Finset I} → Regroup.Tree S → Finset I
  | _, .leaf i => {i}
  | S, .node p kids => p.parts.attach.biUnion fun c =>
    if pass m b S c.val then wins b (kids c.val c.property) else ∅
omit [IsStrictOrderedRing K] in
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
omit [IsStrictOrderedRing K] in
theorem nonemptyWins (b : Mode) {S : Finset I} (t : Regroup.Tree S) : (wins m b t).Nonempty ↔ live m b t := by
  constructor
  · rintro ⟨i,h⟩; exact ⟨i,(winSpec m b t i).mp h⟩
  · rintro ⟨i,h⟩; exact ⟨i,(winSpec m b t i).mpr h⟩

instance packetDec (S A B : Finset I) : Decidable (packet m S A B) := by unfold packet; infer_instance
def partners (S A : Finset I) := (S \ A).powerset.filter (packet m S A)
def firsts (S : Finset I) := S.powerset.filter fun A => (partners m S A).Nonempty
omit [IsStrictOrderedRing K] in
theorem partnersIff (S A B : Finset I) : B∈partners m S A ↔ packet m S A B := by
  rw [partners,Finset.mem_filter]; constructor
  · exact And.right
  · intro o; refine ⟨Finset.mem_powerset.mpr ?_,o⟩
    intro x hx; exact Finset.mem_sdiff.mpr ⟨o.2.2.2.1 hx,fun ha => Finset.disjoint_left.mp o.2.2.2.2.1 ha hx⟩
omit [IsStrictOrderedRing K] in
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

-- 搜索叶子集而不枚举树；返回的组对携带原判据的证明。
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
end ChanLab.Fin.Regroup

namespace ChanLab.Fin.Regroup
variable {I K : Type} [LinearOrder I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (m : Market I K)
def chooseOne (b : Mode) {S : Finset I} (t : Regroup.Tree S) : Option I :=
  let w := wins m b t
  if h : w.Nonempty then some (w.min' h) else none
omit [IsStrictOrderedRing K] in
theorem chosen (b : Mode) {S : Finset I} (t : Regroup.Tree S) {i : I} (h : chooseOne m b t=some i) :
    i∈S ∧ path m b t i := by
  unfold chooseOne at h; dsimp only at h
  split at h
  · rename_i ne; obtain rfl := Option.some.inj h
    exact (winSpec m b t _).mp (Finset.min'_mem _ ne)
  · contradiction
omit [IsStrictOrderedRing K] in
theorem emptyChoice (b : Mode) {S : Finset I} (t : Regroup.Tree S) : chooseOne m b t=none ↔ ¬live m b t := by
  rw [←nonemptyWins]; unfold chooseOne; dsimp only; split <;> rename_i h <;> simp [h]
theorem weakReturns {S : Finset I} (t : Regroup.Tree S) : ∃ i∈S, chooseOne m .weak t=some i ∧ path m .weak t i := by
  cases e : chooseOne m .weak t with
  | none => exact ((emptyChoice m _ t).mp e (weakWinner m t)).elim
  | some i => have h := chosen m _ t e; exact ⟨i,h.1,rfl,h.2⟩
end ChanLab.Fin.Regroup

namespace ChanLab.Fin.Regroup
variable {I : Type} [LinearOrder I]
/-- 逐次单列余组的最小名字，补齐一棵可执行的真二叉树。 -/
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

omit [LinearOrder I] in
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

def arb {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (m : Market I K) (S : Finset I) :
    Option (Regroup.Tree S) := (findPair m S).map fun q => plant m q.property comb
theorem returned {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (m : Market I K) (S : Finset I)
    (t : Regroup.Tree S) (h : arb m S=some t) : binary t ∧ ¬live m .strict t := by
  unfold arb at h; cases e : findPair m S with
  | none => simp [e] at h
  | some q =>
    simp only [e,Option.map_some,Option.some.injEq] at h
    subst t; exact ⟨binPlant m q.property comb combBin,deadPlant m q.property comb⟩
end ChanLab.Fin.Regroup

namespace ChanLab.Fin.Regroup
variable {I K : Type} [LinearOrder I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
theorem namedEvery (m : Market I K) (S : Finset I) :
    findPair m S = none ↔ ∀ t : Regroup.Tree S, ∃ i ∈ S,
      chooseOne m .strict t = some i ∧ path m .strict t i := by
  rw [noneIff]
  constructor
  · intro all t
    cases eq : chooseOne m .strict t with
    | none => exact ((emptyChoice m _ t).mp eq (all t)).elim
    | some i =>
      have h := chosen m _ t eq
      exact ⟨i,h.1,rfl,h.2⟩
  · rintro h t
    obtain ⟨i,hi,_,p⟩ := h t
    exact ⟨i,hi,p⟩

theorem failureOutput (m : Market I K) (S : Finset I) :
    obstruction m S ↔ ∃ t : Regroup.Tree S, arb m S = some t ∧
      binary t ∧ chooseOne m .strict t = none ∧
      ∃ i ∈ S, chooseOne m .weak t = some i ∧ path m .weak t i := by
  constructor
  · intro o
    cases e : findPair m S with
    | none => exact ((uniformIff m S).mp ((noneIff m S).mp e) o).elim
    | some q =>
      let t := plant m q.property comb
      have h : arb m S = some t := by simp [arb,e,t]
      obtain ⟨b,d⟩ := returned m S t h
      exact ⟨t,h,b,(emptyChoice m _ t).mpr d,weakReturns m t⟩
  · rintro ⟨t,_,_,n,_⟩
    exact necessity m t ((emptyChoice m _ t).mp n)

end ChanLab.Fin.Regroup
