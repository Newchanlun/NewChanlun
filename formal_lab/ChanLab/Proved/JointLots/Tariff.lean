module

public import ChanLab.Proved.JointLots.Lots

/-! 十种计分方向。每拍分别求最高分，允许装入超过某行目标的同类手；单位手只计入总股数。 -/

@[expose] public section

namespace ChanLab.JointLots.Ten

inductive Face
  | f001 | f011 | f012 | f023 | f034
  | f112 | f122 | f123 | f134 | f234
  deriving DecidableEq

def weight : Face → Nat × Nat × Nat
  | .f001 => (0,0,1)
  | .f011 => (0,1,1)
  | .f012 => (0,1,2)
  | .f023 => (0,2,3)
  | .f034 => (0,3,4)
  | .f112 => (1,1,2)
  | .f122 => (1,2,2)
  | .f123 => (1,2,3)
  | .f134 => (1,3,4)
  | .f234 => (2,3,4)

/-- 三位权重分别乘以二、三、四股的手数。 -/
def bill (b c d : Nat) (i : Face) : Nat :=
  (weight i).1 * b + (weight i).2.1 * c + (weight i).2.2 * d

/-- 一拍能装下的整数手数的最高分。容量 1、2、5 在部分方向上须单列。 -/
def rate (s : Nat) : Face → Nat
  | .f001 => s / 4
  | .f011 => s / 3
  | .f012 => s / 4 + (s+1) / 4
  | .f023 => if s = 2 then 0 else 3*s / 4
  | .f034 => if s < 3 then 0 else if s = 5 then 4 else s
  | .f112 => s / 2
  | .f122 => 2*s / 3
  | .f123 => 3*s / 4
  | .f134 => if s = 1 ∨ s = 2 ∨ s = 5 then s-1 else s
  | .f234 => if s = 1 then 0 else s

def budget (ss : List Nat) (i : Face) : Nat := (ss.map fun s => rate s i).sum

def Pass (ss : List Nat) (b c d : Nat) : Prop := ∀ i, bill b c d i ≤ budget ss i

theorem more (s : Nat) (ss : List Nat) (i : Face) :
    budget (s::ss) i = rate s i + budget ss i := by simp [budget]

theorem bill_add (b c d x y z : Nat) (i : Face) :
    bill (b+x) (c+y) (d+z) i = bill b c d i + bill x y z i := by
  simp only [bill, Nat.mul_add]; omega

theorem upper {s b c d : Nat} (fits : 2*b+3*c+4*d ≤ s) (i : Face) :
    bill b c d i ≤ rate s i := by
  have small : s ≤ 2 → c = 0 ∧ d = 0 := by omega
  cases i <;> simp [rate, bill, weight] <;> (try split_ifs) <;> omega

/-- 从容量 6 起，每增加 12 股便多出固定分数。不能省去下界，例如 034 在 5 和 17 时是 4 和 17。 -/
theorem period {s : Nat} (hs : 6 ≤ s) (i : Face) :
    rate (s+12) i = rate s i + rate 12 i := by
  cases i <;> simp [rate] <;> (try split_ifs) <;> omega

/-- 逐拍给出达到各支撑值的整手表。可把余数 2 与一手 4 一并换成两手 3。 -/
def best (s : Nat) : Face → Nat × Nat × Nat
  | .f001 => (0,0,s/4)
  | .f011 => (0,s/3,0)
  | .f012 => (0,s%4/3,s/4)
  | .f023 => if s%4 = 2 ∧ 6 ≤ s then (0,2,s/4-1) else (0,s%4/3,s/4)
  | .f034 | .f134 =>
    let d := min (s%3) (s/4)
    let c := (s-4*d)/3
    ((s-4*d-3*c)/2,c,d)
  | .f112 => (s/2,0,0)
  | .f122 => (s%3/2,s/3,0)
  | .f123 => (if s%4 = 2 then 1 else 0,s%4/3,s/4)
  | .f234 => if s%2 = 1 ∧ 3 ≤ s then (s/2-1,1,0) else (s/2,0,0)

theorem tight (s : Nat) (i : Face) :
    let (b,c,d) := best s i
    2*b+3*c+4*d ≤ s ∧ bill b c d i = rate s i := by
  cases i <;> simp [best, rate, bill, weight] <;> (try split_ifs) <;> (try simp) <;> omega

theorem pass_of_pack {ss a b c d} (p : Pack ss a b c d) : Pass ss b c d := by
  induction p with
  | nil => intro i; simp [bill]
  | @add ss a b c d s x y z w ok _ ih =>
    intro i
    rw [more, bill_add]
    exact Nat.add_le_add (upper (by omega) i) (ih i)

end ChanLab.JointLots.Ten
