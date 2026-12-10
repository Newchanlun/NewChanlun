import Contract
import Mathlib.Data.Fintype.Pigeonhole
open Chan.Defs Chan.Defs.Base Chan.Defs.Path Chan.Defs.Order
namespace Chan.Exec
universe u v
variable {A : Type u} {B : Type v} {O : Type v}

/-- 有限状态实现（读数型）：存在状态类型有限的增量机精化 `f`。只对有限值读数有内容：
值域无穷时恒假（`not_finiteStateImpl_of_infinite_range`）。 -/
def FiniteStateImpl (f : History A → B) : Prop :=
  ∃ m : Machine.{u, v, 0} A B, Finite m.State ∧ Refines m f
/-- 两段历史可被某个共同后缀区分。 -/
def Distinguishes (f : History A → B) (h h' : History A) : Prop :=
  ∃ t, f (h ++ t) ≠ f (h' ++ t)

/-- Nerode 型无穷见证：有一列两两可区分的历史。 -/
def NerodeInfinite (f : History A → B) : Prop :=
  ∃ hs : Nat → History A, Pairwise fun i j => Distinguishes f (hs i) (hs j)

/-- [N] 鸽笼：两两可区分的无穷历史列排除读数型有限状态实现。 -/
theorem not_finiteStateImpl_of_nerodeInfinite (f : History A → B) (hf : NerodeInfinite f) :
    ¬ FiniteStateImpl f := by
  rintro ⟨m, hfin, hm⟩
  have := hfin
  obtain ⟨hs, hpair⟩ := hf
  obtain ⟨i, j, hij, hsame⟩ := Finite.exists_ne_map_eq_of_infinite (fun n => m.run (hs n))
  obtain ⟨t, ht⟩ := hpair hij
  apply ht
  rw [← hm (hs i ++ t), ← hm (hs j ++ t)]
  simp only [Machine.run] at hsame
  simp only [Machine.eval, Machine.run, List.foldl_append, hsame]

/-- 第 2 项正题（未判）：某个有限格上，「端点表是否为空」这一布尔读数的 Nerode 无穷，即没有有限自动机能在线判定。 -/
def PenEmptyNerodeConj (policy : InitIncludePolicy) (p : PenExecParams) : Prop :=
  ∃ n, NerodeInfinite (fun h : History (GridBar n) => (pivotView n policy p h).isEmpty)

end Chan.Exec
