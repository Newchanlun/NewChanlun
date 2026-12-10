import Geom
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.SetTheory.Cardinal.Finite
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt Chan.Proofs.PenBridge Chan.Exec Chan.Proofs.SegLand
namespace R2.SegEmpty
universe u
variable {P:Type u} [LinearOrder P]
/-- 输入只保留方向与两端极值；不保存原始位置、完整价列或笔表。 -/
abbrev Letter (P:Type u):=Dir × P × P
def letter (p:Pen P):Letter P:=(p.dir,p.start.pivot.extreme,p.stop.pivot.extreme)
-- 三个无参数状态：初始、接受、拒绝；四种有参数状态：跳过第二笔、检第三笔、跳过一笔、检下一奇数笔。
inductive S (P:Type u) where
| start | yes | no
| one (d:Dir) (x:P) | two (d:Dir) (x:P) | skip (d:Dir) (x:P) | test (d:Dir) (x:P)
def code : S P → Fin 3 ⊕ (Fin 4 × Bool × P)
 | .start=>.inl 0 | .yes=>.inl 1 | .no=>.inl 2
 | .one d x=>.inr (0,decide (d=.up),x) | .two d x=>.inr (1,decide (d=.up),x)
 | .skip d x=>.inr (2,decide (d=.up),x) | .test d x=>.inr (3,decide (d=.up),x)
omit [LinearOrder P] in
theorem codeInj:Function.Injective (code (P:=P)):=by
 intro a b h;cases a <;> cases b <;> simp_all [code] <;> (rename_i u _ v _;cases u <;> cases v <;> simp_all)
instance [Finite P]:Finite (S P):= Finite.of_injective code codeInj
def step : S P→Letter P→S P
 | .start,(d,x,_)=>.one d x
 | .yes,_=>.yes | .no,_=>.no
 | .one d x,_=>.two d x
 | .two d x,(_,_,z)=>if advances d z x then .no else if advances d x z then .yes else .skip d x
 | .skip d x,_=>.test d x
 | .test d x,(_,_,z)=>if advances d x z then .yes else .skip d x
def accepts:S P→Bool | .yes=>true | _=>false
def reader : Machine (Letter P) Bool:=⟨S P,.start,step,fun s=>!(accepts s)⟩
/-- 某个从零数偶位的笔终点严格顺向。 -/
def evenHit (d:Dir) (x:P) (l:List (Pen P)):Prop:=
 ∃ j z,l[2*j]?=some z ∧ advances d x z.stop.pivot.extreme=true
theorem hit0 (d:Dir) (x:P):¬evenHit d x []:=by simp [evenHit]
theorem hit1 (d:Dir) (x:P) (a:Pen P):evenHit d x [a] ↔ advances d x a.stop.pivot.extreme=true:=by
 constructor
 · rintro ⟨j,z,hz,ha⟩
   have bound:2*j<1:=List.getElem?_eq_some_iff.mp hz |>.1
   have eq:j=0:=by omega
   subst j;simp only [Nat.mul_zero,List.getElem?_cons_zero,Option.some.injEq] at hz;subst z;exact ha
 · intro h;exact ⟨0,a,rfl,h⟩
theorem hitMore (d:Dir) (x:P) (a b:Pen P) (t:List (Pen P)):
 evenHit d x (a::b::t) ↔ advances d x a.stop.pivot.extreme=true ∨ evenHit d x t:=by
 constructor
 · rintro ⟨j,z,hz,h⟩;cases j with
   | zero=>simp only [Nat.mul_zero,List.getElem?_cons_zero,Option.some.injEq] at hz;subst z;exact Or.inl h
   | succ j=>exact Or.inr ⟨j,z,by simpa only [Nat.mul_succ,List.getElem?_cons_succ] using hz,h⟩
 · rintro (h|⟨j,z,hz,h⟩)
   · exact ⟨0,a,rfl,h⟩
   · exact ⟨j+1,z,by simpa only [Nat.mul_succ,List.getElem?_cons_succ] using hz,h⟩
def readFrom (s:S P) (xs:List (Pen P)):Bool:=accepts ((xs.map letter).foldl step s)
theorem readCons (s:S P) (a:Pen P) (xs:List (Pen P)):readFrom s (a::xs)=readFrom (step s (letter a)) xs:=rfl
@[simp] theorem readYes (xs:List (Pen P)): readFrom .yes xs=true:=by induction xs with | nil=>rfl | cons _ _ ih=>exact ih
@[simp] theorem readNo (xs:List (Pen P)): readFrom .no xs=false:=by induction xs with | nil=>rfl | cons _ _ ih=>exact ih
theorem readTest (d:Dir) (x:P) (xs:List (Pen P)): readFrom (.test d x) xs=true ↔ evenHit d x xs:=by
 match xs with
 | []=>simp [readFrom,accepts,hit0]
 | [a]=>rw [hit1,readCons];by_cases h:advances d x a.stop.pivot.extreme=true <;> simp [step,letter,h,readFrom,accepts]
 | a::b::t=>
   rw [hitMore,readCons];by_cases h:advances d x a.stop.pivot.extreme=true
   · simp [step,letter,h]
   · simp only [step,letter,h,ite_false,Bool.false_eq_true, false_or];exact readTest d x t
theorem wordEq (r:PenRule) (bars:List (MergedBar P)) (tie:PenTiePolicy):
 let ps:=parsePens r bars tie
 reader.eval (ps.map letter)=(segmentTrace .main ps 0).isEmpty:=by
 dsimp only
 have orig:=firstOnly _ (parsePens_isChain_links r bars tie) (parsePens_penGeometry r bars tie)
 cases e:parsePens r bars tie with
 | nil=>
   rw [e] at orig
   have h:segmentTrace .main ([]:List (Pen P)) 0=[]:=by simpa [Admits,sizes] using orig
   rw [h];rfl
 | cons a rest=>
   cases rest with
   | nil=>
     rw [e] at orig
     have h:segmentTrace .main [a] 0=[]:=by simpa [Admits,sizes] using orig
     rw [h];rfl
   | cons b rest=>
     cases rest with
     | nil=>
       rw [e] at orig
       have h:segmentTrace .main [a,b] 0=[]:=by simpa [Admits,sizes] using orig
       rw [h];rfl
     | cons c t=>
       have eq:=batchPrices r bars tie a b c t e
       rw [e] at eq
       have aft: readFrom (.start:S P) (a::b::c::t)=true ↔ (¬advances a.dir c.stop.pivot.extreme a.start.pivot.extreme=true) ∧ evenHit a.dir a.start.pivot.extreme (c::t):=by
         change readFrom (if advances a.dir c.stop.pivot.extreme a.start.pivot.extreme then .no else if advances a.dir a.start.pivot.extreme c.stop.pivot.extreme then .yes else .skip a.dir a.start.pivot.extreme) t=true ↔ _
         rw [←readTest,readCons];simp only [step,letter]
         by_cases back: advances a.dir c.stop.pivot.extreme a.start.pivot.extreme=true <;> simp [back];rfl
       change Bool.not (readFrom .start (a::b::c::t)) = _
       have bi:readFrom .start (a::b::c::t)=true ↔ segmentTrace .main (a::b::c::t) 0≠[]:=aft.trans eq.symm
       cases z:readFrom .start (a::b::c::t) <;> simp_all
theorem stateSlots (n:Nat):Nat.card (S (Fin n))≤3+8*n:=by
 have h:=Nat.card_le_card_of_injective (code (P:=Fin n)) codeInj
 simp at h;omega
#print axioms wordEq
#print axioms stateSlots
end R2.SegEmpty
