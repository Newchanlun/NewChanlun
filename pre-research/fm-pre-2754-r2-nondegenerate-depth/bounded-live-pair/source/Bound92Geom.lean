import BoundPath
open Chan.Defs Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Level
open R2.CanonDeep R2.StreamDepth R2.Nested R2.ND
namespace R2.Bounded
theorem cycleMod {α:Type} {w:Nat→α} {P:Nat} (p:0<P) (cy:∀i,w (i+P)=w i) (i:Nat) :
 w i=w (i%P) := by
 induction i using Nat.strong_induction_on with
 | ind i ih=>
   by_cases e:i<P
   · rw [Nat.mod_eq_of_lt e]
   · have eq:i-P+P=i:=by omega
     calc w i=w (i-P+P):=congrArg w eq.symm
          _=w (i-P):=cy _
          _=w ((i-P)%P):=ih _ (by omega)
          _=w (i%P):=by conv_rhs=>rw [←eq,Nat.add_mod_right]
namespace Case92
def inverse: List ℚ→ℚ→ℚ
| [],x=>x
| [a],x=>a+x
| a::b::t,x=>if x<1 then a+x*(b-a) else inverse (b::t) (x-1)
theorem zero (a:ℚ) (l:List ℚ):inverse (a::l) 0=a:=by cases l <;> simp [inverse]
theorem increasing (l:List ℚ) (h:l.Pairwise (·<·)):StrictMono (inverse l):=by
 induction l with
 | nil=>intro _ _ e;exact e
 | cons a l ih=>
  cases l with
  | nil=>intro x y e;simpa [inverse] using e
  | cons b l=>
   have ab:a<b:=(List.pairwise_cons.mp h).1 b List.mem_cons_self
   have ch:=ih (List.pairwise_cons.mp h).2
   intro x y xy;by_cases hx:x<1 <;> by_cases hy:y<1
   · simp only [inverse,ite_eq_left hx,ite_eq_left hy,add_lt_add_iff_left]
     exact mul_lt_mul_of_pos_right xy (sub_pos.mpr ab)
   · have lb:b≤inverse (b::l) (y-1):=by
       calc b = inverse (b::l) 0 :=(zero b l).symm
            _ ≤ inverse (b::l) (y-1) := ch.monotone (by linarith)
     have small:x*(b-a)<1*(b-a):=mul_lt_mul_of_pos_right hx (sub_pos.mpr ab)
     simp only [inverse,ite_eq_left hx,ite_eq_right (hy)] -- 下一段在 y−1 处的值由归纳读回
     linarith
   · exact (hx (xy.trans hy)).elim
   · change (if x<1 then _ else _) < (if y<1 then _ else _)
     simp only [hx,hy,ite_false];exact ch (sub_lt_sub_right xy 1)
def ladder : List ℚ := [0,11,22,33,44,45,56,67,68,79,80,91]
def topScale : OrderEmb ℚ ℚ := .strict (inverse ladder) (increasing ladder (by decide +kernel))
def upperChart (i:Nat) := chart (if i%2=0 then 100 else 191) topScale (negCell i)
def upper := chopped upperChart
def sky (i:Nat):E:=if i%2=0 then (100,191) else (191,100)
theorem topLink : Link upper sky := by
 apply choppedLink;intro i;by_cases e:i%2=0 <;> simp [sky,upperChart,negCell,e,parent,px,chart,OrderEmb.strict,topScale] <;> decide +kernel
theorem upperCycle (i:Nat) : upper (i+42)=upper i := chartChop upperChart (P:=2) (by decide)
 (fun j=>by simp [upperChart,negCell]) i

/-- 前十格不伸缩，把本边的全部余宽留给末格。 -/
def stretch (w:ℚ) (h:11≤w):OrderEmb ℚ ℚ :=
 .strict (fun x=>x+max (x-10) 0*(w-11)) (by
   intro x y lt
   exact add_lt_add_of_lt_of_le lt (mul_le_mul_of_nonneg_right
    (max_le_max_right 0 (sub_le_sub_right lt.le _)) (sub_nonneg.mpr h)))
def wid (j:Fin 42) := |(upper j.val).2-(upper j.val).1|
theorem wide : ∀j:Fin 42, 11≤wid j := by decide +kernel
def slot (i:Nat):Fin 42:=⟨i%42,Nat.mod_lt _ (by decide)⟩
def bottomF (j:Fin 42) := chart (upper j.val).1 (stretch (wid j) (wide j)) (negCell j.val)
def bottomChart (i:Nat):=bottomF (slot i)
def lower := chopped bottomChart
theorem localEnds : ∀j:Fin 42, upper j.val=parent (bottomF j) (negCell j.val) := by decide +kernel
theorem lowerLink : Link lower upper := by
 apply choppedLink;intro i
 have eq:=localEnds (slot i)
 have sg:negCell (slot i).val=negCell i:=by change decide ((i%42)%2≠0)=decide (i%2≠0);rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 42)]
 rw [sg] at eq
 exact (cycleMod (by decide) upperCycle i).trans eq
theorem lowerCycle (i:Nat) : lower (i+882)=lower i := chartChop bottomChart (P:=42) (by decide)
 (fun j=>by simp [bottomChart,slot]) i
theorem skyJoin : Joined sky := by
 intro i;by_cases e:i%2=0
 · simp [sky,e,show (i+1)%2≠0 by omega]
 · simp [sky,e,show (i+1)%2=0 by omega]
def quote := prices lower
def index (x:ℚ):Nat := x.num.toNat-100
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem localGrid : ∀j:Fin 882, index (quote j.val)<92 ∧ quote j.val=100+(index (quote j.val):ℚ) := by decide +kernel
theorem onGrid (i:Nat):∃j:Fin 92,quote i=100+(j.val:ℚ) := by
 have c:quote i=quote (i%882):=congrArg Prod.fst (cycleMod (by decide) lowerCycle i)
 obtain ⟨lt,px⟩:=localGrid ⟨i%882,Nat.mod_lt _ (by decide)⟩
 exact ⟨⟨_,lt⟩,c.trans px⟩
end Case92
end R2.Bounded
