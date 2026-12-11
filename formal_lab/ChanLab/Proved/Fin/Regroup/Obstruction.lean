module

public import ChanLab.Proved.Fin.Regroup.Named

/-! 见编制后再取名：在全败树中提取同倍率的两组，反过来用它们构造失败树。 -/

@[expose] public section

namespace ChanLab.Fin.Regroup
variable {I K : Type} [DecidableEq I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (m : Market I K)
def live (mode : Mode) {S : Finset I} (t : Regroup.Tree S) := ∃ i∈S, path m mode t i
def packet (S A B : Finset I) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ A⊆S ∧ B⊆S ∧ Disjoint A B ∧ m.rate A=m.rate B ∧ m.rate S≤m.rate A
def obstruction (S : Finset I) := ∃ A B, packet m S A B

omit [DecidableEq I] [IsStrictOrderedRing K] in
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
end ChanLab.Fin.Regroup

namespace ChanLab.Fin.Regroup
variable {I : Type} [DecidableEq I]
omit [DecidableEq I] in
theorem apartNe {A B : Finset I} (a : A.Nonempty) (d : Disjoint A B) : A≠B := by
  rintro rfl; obtain ⟨i,hi⟩ := a; exact Finset.disjoint_left.mp d hi hi
def split2 {S A B : Finset I} (a : A.Nonempty) (b : B.Nonempty) (d : Disjoint A B) (u : A∪B=S) : Split S where
  inhabited := u ▸ a.mono Finset.subset_union_left
  parts := {A,B}
  alive h := by simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl <;> assumption
  proper h := by
    subst S; simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · obtain ⟨j,hj⟩ := b
      exact (Finset.ssubset_iff_of_subset Finset.subset_union_left).mpr
        ⟨j,Finset.mem_union_right _ hj,fun jA => Finset.disjoint_left.mp d jA hj⟩
    · obtain ⟨i,hi⟩ := a
      exact (Finset.ssubset_iff_of_subset Finset.subset_union_right).mpr
        ⟨i,Finset.mem_union_left _ hi,Finset.disjoint_left.mp d hi⟩
  apart x y ne := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at x y
    rcases x with rfl|rfl <;> rcases y with rfl|rfl <;> first | exact (ne rfl).elim | exact d | exact d.symm
  cover {i} hi := by
    rw [←u,Finset.mem_union] at hi; rcases hi with hi|hi
    exacts [⟨A,by simp,hi⟩,⟨B,by simp,hi⟩]
def fork {S A B : Finset I} (a : A.Nonempty) (b : B.Nonempty) (d : Disjoint A B)
    (u : A∪B=S) (ta : Regroup.Tree A) (tb : Regroup.Tree B) : Regroup.Tree S :=
  .node (split2 a b d u) fun C hC =>
    if h : C=A then h ▸ ta else
      have hb : C=B := ((Finset.mem_insert.mp hC).resolve_left h |> Finset.mem_singleton.mp)
      hb ▸ tb
theorem binaryFork {S A B : Finset I} (a : A.Nonempty) (b : B.Nonempty) (d : Disjoint A B)
    (u : A∪B=S) (ta : Regroup.Tree A) (tb : Regroup.Tree B) (ha : binary ta) (hb : binary tb) :
    binary (fork a b d u ta tb) := by
  have n := apartNe a d
  refine ⟨by change ({A,B} : Finset (Finset I)).card=2; simp [n],?_⟩
  intro C hc
  change C∈({A,B}:Finset (Finset I)) at hc
  simp only [Finset.mem_insert,Finset.mem_singleton] at hc
  rcases hc with rfl|rfl
  · simpa only [dite_true] using ha
  · simpa only [dite_eq_right n.symm] using hb

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (m : Market I K)
omit [IsStrictOrderedRing K] in
theorem liveFork (mode : Mode) {S A B : Finset I} (a : A.Nonempty) (b : B.Nonempty) (d : Disjoint A B)
    (u : A∪B=S) (ta : Regroup.Tree A) (tb : Regroup.Tree B) :
    live m mode (fork a b d u ta tb) ↔
      (edge m mode S A ∧ live m mode ta) ∨ (edge m mode S B ∧ live m mode tb) := by
  unfold fork; rw [nodeLive]; have n := apartNe a d
  constructor
  · rintro ⟨C,hc,e,h⟩
    have v : C=A ∨ C=B := by simpa only [split2,Finset.mem_insert,Finset.mem_singleton] using hc
    rcases v with rfl|rfl
    · exact Or.inl ⟨e,by simpa using h⟩
    · exact Or.inr ⟨e,by simpa only [dite_eq_right n.symm] using h⟩
  · rintro (⟨e,h⟩|⟨e,h⟩)
    · exact ⟨A,by simp [split2],e,by simpa using h⟩
    · exact ⟨B,by simp [split2],e,by simpa only [dite_eq_right n.symm] using h⟩
theorem merged {A B : Finset I} (a : A.Nonempty) (b : B.Nonempty) (d : Disjoint A B) (e : m.rate A=m.rate B) :
    m.rate (A∪B)=m.rate A := by
  have z : m.excess (A∪B) (m.rate A)=0 := by
    rw [Market.excess,Finset.sum_union d]
    change m.excess A (m.rate A) + m.excess B (m.rate A)=0
    rw [m.exSelf a,e,m.exSelf b,add_zero]
  rw [m.exRate (a.mono Finset.subset_union_left)] at z
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (m.massPos (a.mono Finset.subset_union_left)).ne')
end ChanLab.Fin.Regroup

namespace ChanLab.Fin.Regroup
variable {I K : Type} [DecidableEq I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
abbrev Fill (I : Type) [DecidableEq I] := ∀ C : Finset I, C.Nonempty → Regroup.Tree C
variable (m : Market I K)
-- 至多指定两处分叉，其余任意合法子树都可补齐。
def plant {S A B : Finset I} (ok : packet m S A B) (fill : Fill I) : Regroup.Tree S :=
  let a := ok.1; let b := ok.2.1; let d := ok.2.2.2.2.1
  let sub := Finset.union_subset ok.2.2.1 ok.2.2.2.1
  let inner := fork a b d rfl (fill A a) (fill B b)
  if eq : A∪B=S then eq ▸ inner else
    let rest := Finset.sdiff_nonempty.mpr ((Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩).not_ge)
    fork (a.mono Finset.subset_union_left) rest Finset.disjoint_sdiff (Finset.union_sdiff_of_subset sub)
      inner (fill _ rest)

theorem deadPlant {S A B : Finset I} (ok : packet m S A B) (fill : Fill I) :
    ¬live m .strict (plant m ok fill) := by
  obtain ⟨a,b,sa,sb,d,e,r⟩ := ok
  have sub := Finset.union_subset sa sb
  have pr := merged m a b d e
  have inside : ¬ live m .strict (fork a b d rfl (fill A a) (fill B b)) := by
    rw [liveFork]; change ¬((m.rate (A∪B)<m.rate A ∧ _) ∨ (m.rate (A∪B)<m.rate B ∧ _))
    simp [pr,e]
  unfold plant
  split
  · rename_i eq; subst S; exact inside
  · rename_i ne
    have rc := (m.edges .weak (a.mono Finset.subset_union_left) (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)).mp (pr ▸ r)
    rw [liveFork]; rintro (⟨_,bad⟩|⟨bad,_⟩)
    · exact inside bad
    · exact (not_lt_of_ge rc) bad

omit [IsStrictOrderedRing K] in
theorem binPlant {S A B : Finset I} (ok : packet m S A B) (fill : Fill I)
    (bf : ∀ C h, binary (fill C h)) : binary (plant m ok fill) := by
  unfold plant; split
  · rename_i eq; subst S; apply binaryFork <;> apply bf
  · apply binaryFork
    · apply binaryFork <;> apply bf
    · apply bf

theorem badIff (S : Finset I) : (∃ t : Regroup.Tree S, ¬live m .strict t) ↔ obstruction m S := by
  refine ⟨fun ⟨t,d⟩ => necessity m t d,?_⟩
  rintro ⟨A,B,o⟩; exact ⟨plant m o (fun _ h => Regroup.Tree.flat h),deadPlant m o _⟩
theorem uniformIff (S : Finset I) : (∀ t : Regroup.Tree S, live m .strict t) ↔ ¬obstruction m S := by
  classical
  rw [←badIff,not_exists]; simp only [not_not]
theorem badBinaryIff (S : Finset I) :
    (∃ t : Regroup.Tree S, binary t ∧ ¬live m .strict t) ↔ obstruction m S := by
  refine ⟨fun ⟨t,_,d⟩ => necessity m t d,?_⟩
  rintro ⟨A,B,o⟩
  let f : Fill I := fun _ h => (binaryFill h).choose
  exact ⟨plant m o f,binPlant m o f (fun _ h => (binaryFill h).choose_spec),deadPlant m o f⟩
end ChanLab.Fin.Regroup

namespace ChanLab.Fin.Regroup
variable {I K : Type} [DecidableEq I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (m : Market I K)
theorem equalRest {S A : Finset I} (a : A.Nonempty) (sub : A⊂S) (eq : m.rate A=m.rate S) :
    m.rate (S \ A)=m.rate S := by
  have d : (S \ A).Nonempty := Finset.sdiff_nonempty.mpr sub.not_ge
  have z := m.exSplit sub.le (m.rate S)
  rw [m.exSelf (a.mono sub.le),←eq,m.exSelf a,add_zero,m.exRate d] at z
  exact (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (m.massPos d).ne')).trans eq

theorem oneRoot {S A : Finset I} (a : A.Nonempty) (sub : A⊂S) (eq : m.rate A=m.rate S)
    (ta : Regroup.Tree A) (tb : Regroup.Tree (S \ A)) :
    ¬live m .strict (fork a (Finset.sdiff_nonempty.mpr sub.not_ge) Finset.disjoint_sdiff
      (Finset.union_sdiff_of_subset sub.le) ta tb) := by
  rw [liveFork]; change ¬((m.rate S<m.rate A ∧ _) ∨ (m.rate S<m.rate (S \ A) ∧ _))
  simp [eq,equalRest m a sub eq]
end ChanLab.Fin.Regroup
