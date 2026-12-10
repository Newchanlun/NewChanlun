import Readout
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Limits
open R2.CanonDeep R2.StreamDepth
namespace R2.UniversalStream
def refineN : Nat→(Nat→E)→Nat→E | 0,w=>w | d+1,w=>fine (refineN d w)
theorem refineAll (d h:Nat) : edge h=refineN d (edge (h+d)) := by
 induction d generalizing h with
 | zero=>rfl
 | succ d ih=>
   calc edge h=fine (edge (h+1)):=self h
        _=fine (refineN d (edge (h+(d+1)))):=by rw [ih (h+1),show h+1+d=h+(d+1) by omega]
        _=_:=rfl
theorem localRefine {v w:Nat→E} (d n:Nat) (same:∀j<n,v j=w j) :
 ∀ j<9^d*n, refineN d v j=refineN d w j := by
 induction d with
 | zero=>simpa [refineN] using same
 | succ d ih=>
   intro i hi;change sub (refineN d v (i/9)) (i%9)=sub (refineN d w (i/9)) (i%9)
   rw [ih (i/9) (by rw [pow_succ,Nat.mul_right_comm (9^d) 9 n] at hi; omega)]
def finitePrice (d i:Nat) : E := refineN d (fun _=>(0,(5/2:ℚ)^d)) i
theorem parentPrefix (d i:Nat) (hi:i<9^d) : edge 0 i=finitePrice d i := by
 rw [refineAll d 0,Nat.zero_add]
 exact localRefine d 1 (v:=edge d) (w:=fun _=>(0,(5/2:ℚ)^d)) (fun j hj=>by
   have e:j=0:=by omega
   rw [e,first]) _ (by simpa using hi)
theorem nested (d i:Nat) (hi:i<9^d) : finitePrice d i=finitePrice (d+1) i := by
 rw [←parentPrefix d i hi,←parentPrefix (d+1) i (by rw [pow_succ];omega)]
theorem startAt (d h i:Nat) : (edge h (9^d*i)).1=(edge (h+d) i).1 := by
 induction d generalizing h with
 | zero=>simp
 | succ d ih=>
   rw [pow_succ,Nat.mul_comm (9^d) 9,Nat.mul_assoc]
   calc (edge h (9*(9^d*i))).1=(sub (edge (h+1) (9^d*i)) 0).1 := by
           rw [self h];simpa using congrArg Prod.fst (fine_index (edge (h+1)) (9^d*i) 0 (by decide))
        _=(edge (h+1) (9^d*i)).1:=by simp [sub,tick]
        _=(edge (h+(d+1)) i).1:=by simpa only [show h+1+d=h+(d+1) by omega] using ih (h+1)
theorem topPrice (d:Nat): x (9^d)=(5/2:ℚ)^d := by
 have e:=startAt d 0 1
 simp only [Nat.zero_add,Nat.mul_one] at e
 change (edge 0 (9^d)).1=_
 rw [e,←(seam d 2 0 (by decide)).1,first]
#print axioms nested
#print axioms topPrice
end R2.UniversalStream
