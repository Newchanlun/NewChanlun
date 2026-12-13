module

public import Mathlib.Data.List.Basic

/-! 同窗整数分配。先固定三股手的逐拍分配，再按四、二、一股顺序检查余量。 -/

@[expose] public section

namespace ChanLab.JointLots

/-- 各手都可用全部拍。容量按股，a,b,c,d 分别是 1、2、3、4 股手的手数。 -/
inductive Pack : List Nat → Nat → Nat → Nat → Nat → Prop where
  | nil : Pack [] 0 0 0 0
  | add {ss a b c d s x y z w}
      (fits : x+2*y+3*z+4*w ≤ s) (tail : Pack ss a b c d) :
      Pack (s::ss) (x+a) (y+b) (z+c) (w+d)

/-- 逐拍摆放三股手，记录同一份剩余容量。 -/
inductive Peel : List Nat → Nat → List Nat → Prop where
  | nil : Peel [] 0 []
  | add {ss c rs} (z r : Nat) (tail : Peel ss c rs) :
      Peel ((3*z+r)::ss) (z+c) (r::rs)

def slots (unit : Nat) : List Nat → Nat
  | [] => 0
  | t::ts => t/unit + slots unit ts

/-- 四股手占两个二股槽。三条界须用同一组余量，而不能分别取最优值。 -/
def Covers (rs : List Nat) (a b d : Nat) : Prop :=
  d ≤ slots 4 rs ∧ 2*d+b ≤ slots 2 rs ∧ 4*d+2*b+a ≤ rs.sum

theorem nested (rs : List Nat) :
    2*slots 4 rs ≤ slots 2 rs ∧ 2*slots 2 rs ≤ rs.sum := by
  induction rs <;> simp only [slots,List.sum_nil,List.sum_cons] <;> omega

theorem necessary {ss a b c d} (p : Pack ss a b c d) :
    ∃ rs, Peel ss c rs ∧ Covers rs a b d := by
  induction p with
  | nil => exact ⟨[],.nil,by unfold Covers; decide⟩
  | @add ss a b c d s x y z w ok tail ih =>
    obtain ⟨rs,h,room⟩ := ih
    refine ⟨(s-3*z)::rs, ?_, ?_⟩
    · have hz : 3*z+(s-3*z) = s := by omega
      simpa only [hz] using Peel.add z (s-3*z) h
    · unfold Covers at *
      simp only [slots,List.sum_cons]
      omega

/-- 在首拍依次放四、二、一股手。若某档尚有余量，已放入该档所有需求。 -/
theorem split {r a b d : Nat} {rs} (room : Covers (r::rs) a b d) :
    ∃ x y w, x+2*y+4*w ≤ r ∧ x ≤ a ∧ y ≤ b ∧ w ≤ d ∧ Covers rs (a-x) (b-y) (d-w) := by
  have rel := nested rs
  let w := min d (r/4)
  let y := min b ((r-4*w)/2)
  let x := min a (r-4*w-2*y)
  have hw : w ≤ d ∧ 4*w ≤ r ∧ (w = d ∨ r < 4*w+4) := by unfold w; omega
  have hy : y ≤ b ∧ 2*y ≤ r-4*w ∧ (y = b ∨ r < 4*w+2*y+2) := by unfold y; omega
  have hx : x ≤ a ∧ x ≤ r-4*w-2*y ∧ (x = a ∨ r = 4*w+2*y+x) := by unfold x; omega
  refine ⟨x,y,w,by omega,hx.1,hy.1,hw.1,?_⟩
  simp only [Covers,slots,List.sum_cons] at room ⊢
  have four : d-w ≤ slots 4 rs := by omega
  have two : 2*(d-w)+(b-y) ≤ slots 2 rs := by omega
  exact ⟨four,two,by omega⟩

theorem sufficient {ss c rs} (h : Peel ss c rs) {a b d} (room : Covers rs a b d) :
    Pack ss a b c d := by
  induction h generalizing a b d with
  | nil =>
    simp only [Covers, slots, List.sum_nil] at room
    rw [show a = 0 by omega, show b = 0 by omega, show d = 0 by omega]
    exact .nil
  | @add ss c rs z r _ ih =>
    obtain ⟨x,y,w,hr,hx,hy,hw,h⟩ := split room
    have p := Pack.add (x:=x) (y:=y) (z:=z) (w:=w) (s:=3*z+r) (by omega) (ih h)
    simpa only [Nat.add_sub_of_le hx,Nat.add_sub_of_le hy,Nat.add_sub_of_le hw] using p

/-- 允许重排各拍，但必须对三股手选定一次分配，才能判断剩余容量。 -/
theorem exact_criterion (ss : List Nat) (a b c d : Nat) :
    Pack ss a b c d ↔ ∃ rs, Peel ss c rs ∧ Covers rs a b d :=
  ⟨necessary, fun ⟨_,h,e⟩ => sufficient h e⟩

/-- 按二、三、四股手的权重计分；逐拍取任一有效上界再求和。 -/
inductive Price (b c d : Nat) : List Nat → Nat → Prop where
  | nil : Price b c d [] 0
  | add {s p ss q} (one : ∀ y z w : Nat, 2*y+3*z+4*w ≤ s → b*y+c*z+d*w ≤ p)
      (tail : Price b c d ss q) : Price b c d (s::ss) (p+q)

theorem charge {ss a b c d p i j k} (pack : Pack ss a b c d)
    (price : Price i j k ss p) : i*b+j*c+k*d ≤ p := by
  induction pack generalizing p with
  | nil => simp
  | @add ss a b c d s x y z w ok _ ih =>
    cases price with
    | add one tail =>
      have q := one y z w (by omega)
      have t := ih tail
      simp only [Nat.mul_add]
      omega

/-- 方向 123 在四拍上最多得 17 分，目标需要 18 分。 -/
theorem weighted_limit : Price 1 2 3 [5,6,6,9] (3+(4+(4+(6+0)))) :=
  .add (by intros; omega) (.add (by intros; omega) (.add (by intros; omega)
    (.add (by intros; omega) .nil)))

theorem cut_pass_but_no_pack : ¬ Pack [5,6,6,9] 0 1 4 3 := by
  intro h
  exact (by decide : ¬ (1*1+2*4+3*3 ≤ 3+(4+(4+(6+0))))) (charge h weighted_limit)

theorem one_more : Pack [5,6,6,10] 0 1 4 3 := by
  exact Pack.add (x:=0) (y:=0) (z:=0) (w:=1) (by decide)
    (Pack.add (x:=0) (y:=0) (z:=2) (w:=0) (by decide)
      (Pack.add (x:=0) (y:=0) (z:=2) (w:=0) (by decide)
        (Pack.add (x:=0) (y:=1) (z:=0) (w:=2) (by decide) .nil)))

theorem support_but_no_pack : ¬ Pack [3,3,3,3] 0 4 1 0 := by
  intro h
  have p : Price 1 1 1 [3,3,3,3] (1+(1+(1+(1+0)))) :=
    .add (by intros; omega) (.add (by intros; omega) (.add (by intros; omega)
      (.add (by intros; omega) .nil)))
  exact (by decide : ¬ (1*4+1*1+1*0 ≤ 1+(1+(1+(1+0))))) (charge h p)

end ChanLab.JointLots
