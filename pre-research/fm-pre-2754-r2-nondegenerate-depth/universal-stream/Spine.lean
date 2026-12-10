import Infinite
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Limits
open R2.CanonDeep R2.StreamDepth
namespace R2.UniversalStream
/-- 单元首边是父边的 2/5；反向读取九进位数字，0 下标时落在第 h 层首根父边。 -/
def edge (h i:Nat) : E :=
 if hi:i=0 then (0,(5/2:ℚ)^h)
 else sub (edge (h+1) (i/9)) (i%9)
termination_by i
decreasing_by exact Nat.div_lt_self (by omega) (by decide)
theorem first (h:Nat) : edge h 0=(0,(5/2:ℚ)^h) := by rw [edge];simp
theorem self (h:Nat) : edge h=fine (edge (h+1)) := by
 funext i
 by_cases hi:i=0
 · subst i;simp only [fine,Nat.zero_div,Nat.zero_mod,first,sub,tick,pt,pow_succ];congr 1 <;> ring
 · rw [edge]; simp [hi,fine]
theorem strict (h n:Nat) : Strict (edge h) n := by
 intro i hiN
 induction i using Nat.strong_induction_on generalizing h with
 | ind i ih=>
   by_cases hi:i=0
   · subst i;rw [first];change (0:ℚ)≠(5/2:ℚ)^h;positivity
   · rw [edge];simp only [hi]
     exact sub_neq _ (ih (i/9) (Nat.div_lt_self (by omega) (by decide)) (h+1) (by omega)) _ (by omega)
theorem seam (h n:Nat) : Seam (edge h) n := by
 induction n generalizing h with
 | zero=>intro i hi;omega
 | succ n ih=>
   by_cases hn:n=0
   · intro i hi;omega
   · intro i hi;rw [self h]
     exact seamFine (strict (h+1) n) (ih (h+1)) i (by omega)
theorem alternatingDir (h j:Nat) :
 orient (edge h j)=if j%2=0 then .up else .down := by
 induction j with
 | zero=>rw [first];simp [orient,show (0:ℚ)<(5/2:ℚ)^h by positivity]
 | succ j ih=>
   have ne:=(seam h (j+2) j (by omega)).2
   by_cases e:j%2=0
   · have ee:(j+1)%2≠0:=by omega
     simp only [e,ite_true] at ih
     rw [ih] at ne;simp only [ee,ite_false];cases hd:orient (edge h (j+1)) <;> simp_all
   · have ee:(j+1)%2=0:=by omega
     simp only [e,ite_false] at ih
     rw [ih] at ne;simp only [ee,ite_true];cases hd:orient (edge h (j+1)) <;> simp_all
theorem alternatingKind (h j:Nat) : kind (edge h j)=if j%2=0 then .uptrend else .downtrend := by
 have ho:=alternatingDir h j
 by_cases e:(edge h j).1 < (edge h j).2 <;> by_cases p:j%2=0 <;> simp_all [kind,orient]
/-- x 是一个固定函数，取价不接受“目标 k”参数。 -/
def x : InfPath ℚ := prices (edge 0)
def base (n:Nat) := closedTicks (prefixOf x n)
theorem units (m:Nat) : (base (m+2)).items=items (edge 0) m 1 :=
 ticks_path _ (strict _) (seam _) _
#print axioms self
#print axioms seam
#print axioms units
end R2.UniversalStream
