module

public import ChanLab.Proved.JointLots.Place
public import ChanLab.Proved.JointLots.Small

/-! 十方向与总股数判据。每步只减一手，直到整除链能解决余题。 -/

@[expose] public section

namespace ChanLab.JointLots.Ten

/-- a,b,c,d 为手数，每一拍的容量按股给定。 -/
def Fits (ss : List Nat) (a b c d : Nat) : Prop :=
  a+2*b+3*c+4*d ≤ ss.sum ∧ Pass ss b c d

/-- 任点一拍 s（写到表头），不改变其他拍的容量。选择只能来自尚有需求的手型。 -/
theorem step {s a b c d : Nat} {ss : List Nat} (hs : 3 ≤ s)
    (h : Fits (s::ss) a b (c+1) d) :
    Fits ((s-3)::ss) a b c d ∨
    (0 < d ∧ 4 ≤ s ∧ Fits ((s-4)::ss) a b (c+1) (d-1)) ∨
    (d = 0 ∧ 0 < b ∧ Fits ((s-2)::ss) a (b-1) (c+1) d) := by
  obtain ⟨vol,ok⟩ := h
  rw [List.sum_cons] at vol
  cases d with
  | succ d =>
    rcases place hs ok with h3 | ⟨s4,h4⟩
    · exact .inl ⟨by rw [List.sum_cons]; omega,h3⟩
    · exact .inr (.inl ⟨by omega,s4,by rw [List.sum_cons]; omega,h4⟩)
  | zero =>
    cases b with
    | zero => exact .inl ⟨by rw [List.sum_cons]; omega,place_three hs ok⟩
    | succ b =>
      rcases place_small hs ok with h3 | h2
      · exact .inl ⟨by rw [List.sum_cons]; omega,h3⟩
      · exact .inr (.inr ⟨rfl,by omega,by rw [List.sum_cons]; omega,h2⟩)

private theorem perm_pack {ss ts : List Nat} (e : ss.Perm ts) {a b c d : Nat}
    (h : Pack ss a b c d) : Pack ts a b c d := by
  induction e generalizing a b c d with
  | nil => exact h
  | cons s _ ih =>
    cases h with
    | add fit rest => exact .add fit (ih rest)
  | swap s t ss =>
    cases h with
    | add ft tail =>
      cases tail with
      | add fs rest =>
        simpa only [Nat.add_left_comm] using Pack.add fs (Pack.add ft rest)
  | trans _ _ ih jk => exact jk (ih h)

private theorem perm_fits {ss ts : List Nat} (e : ss.Perm ts) {a b c d : Nat}
    (h : Fits ss a b c d) : Fits ts a b c d := by
  refine ⟨e.sum_nat ▸ h.1,fun i => ?_⟩
  unfold budget
  rw [← (e.map _).sum_nat]
  exact h.2 i

private theorem enough {ss : List Nat} {b c d : Nat} (h : Pass ss b (c+1) d) :
    ∃ s ∈ ss, 3 ≤ s := by
  have f : c+1+d ≤ budget ss .f011 := by simpa [bill,weight] using h .f011
  by_contra bad
  have all : ∀ s ∈ ss, s < 3 := fun s mem => Nat.lt_of_not_ge fun yes => bad ⟨s,mem,yes⟩
  have zero : budget ss .f011 = 0 := by
    clear f h bad
    induction ss with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.forall_mem_cons] at all
      rw [more,rate,ih all.2,Nat.div_eq_of_lt all.1]
  omega

private theorem refill {ss : List Nat} {s a b c d : Nat} (x y z : Nat)
    (ok : 2*x+3*y+4*z ≤ s)
    (rest : Pack ((s-(2*x+3*y+4*z))::ss) a b c d) :
    Pack (s::ss) a (b+x) (c+y) (d+z) := by
  cases rest with
  | @add ss a b c d _ w i j k fit tail =>
    simpa only [Nat.add_right_comm] using
      Pack.add (s:=s) (x:=w) (y:=i+x) (z:=j+y) (w:=k+z) (by omega) tail

private theorem divisible {ss : List Nat} {a b d : Nat} (h : Fits ss a b 0 d) :
    Pack ss a b 0 d := by
  have eq : budget ss .f001 = slots 4 ss ∧ budget ss .f112 = slots 2 ss ∧ Peel ss 0 ss := by
    clear h
    induction ss with
    | nil => exact ⟨rfl,rfl,.nil⟩
    | cons s ss ih =>
      refine ⟨by rw [more,rate,slots,ih.1],by rw [more,rate,slots,ih.2.1],?_⟩
      simpa using Peel.add 0 s ih.2.2
  apply sufficient eq.2.2
  have h4 := h.2 .f001
  have h2 := h.2 .f112
  have vol := h.1
  simp [eq.1,eq.2.1,bill,weight] at h4 h2
  exact ⟨h4,by omega,by omega⟩

/-- 先按任一可用拍消去一手，直至只剩 1、2、4 的整除链。 -/
theorem recover {ss : List Nat} {a b c d : Nat} (h : Fits ss a b c d) :
    Pack ss a b c d := by
  cases c with
  | zero => exact divisible h
  | succ c =>
    obtain ⟨s,mem,hs⟩ := enough h.2
    have e := List.perm_cons_erase mem
    apply perm_pack e.symm
    rcases step hs (perm_fits e h) with h3 | ⟨hd,s4,h4⟩ | ⟨rfl,hb,h2⟩
    · exact refill 0 1 0 (by omega) (recover h3)
    · simpa only [Nat.add_zero,Nat.sub_add_cancel hd] using
        refill (s:=s) 0 0 1 s4 (recover h4)
    · simpa only [Nat.add_zero,Nat.sub_add_cancel hb] using
        refill (s:=s) 1 0 0 (by omega) (recover h2)
termination_by b+c+d
decreasing_by all_goals omega

/-- 对任意拍数，十个逐拍整数支撑上界和总股数不等式恰好刻画共同实成。 -/
theorem exact_ten (ss : List Nat) (a b c d : Nat) :
    Pack ss a b c d ↔ Fits ss a b c d := by
  refine ⟨fun h => ⟨?_,pass_of_pack h⟩,recover⟩
  induction h with
  | nil => simp
  | add fit _ ih => rw [List.sum_cons]; omega

end ChanLab.JointLots.Ten
