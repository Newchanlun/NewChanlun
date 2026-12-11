import Edges
namespace Phase.Wave
open Index
/-- j=1 是首槽；1..h 为未移的槽，h+1..k 已右移两格。 -/
def atSlot (h j:Nat):Nat:=5*j+(if h<j then 2 else 0)
inductive Act | before (y x:Nat) | after (x y:Nat) | move (x:Nat) | insert (x y:Nat)
  deriving DecidableEq,Repr
/-- 原生 repair 的四种合法动作。调用方从左到右；同一槽首尾扩展优先，
    其次择优，再次插入。when extending: current pivot first, then ascending centers. -/
def admits (N k h j:Nat) (op:Act):Prop:=
 let a:=atSlot h j;let b:=atSlot h (j+1);let p:=atSlot h (j-1)
 match op with
 | .before y x=>j=1 ∧ 0<y ∧ x≤N ∧ eqv x a ∧ edge y x ∧ edge x b
 | .after x y=>j=k ∧ y≤N ∧ eqv x a ∧ edge p x ∧ edge x y
 | .move x=>0<x ∧ x≤N ∧ prefer x a ∧ (j=1 ∨ edge p x) ∧ (j=k ∨ edge x b)
 | .insert x y=>j<k ∧ edge a x ∧ edge x y ∧ edge y b
theorem clearLeft {N k h j} (jh:j<h) (hk:h≤k) (pos:0<j) (op:Act):
    ¬admits N k h j op:=by
  have v:atSlot h j=5*j:=by simp [atSlot,show ¬h<j by omega]
  have b:atSlot h (j+1)=5*j+5:=by simp [atSlot,show ¬h<j+1 by omega,Nat.mul_succ]
  have p:atSlot h (j-1)=5*(j-1):=by simp [atSlot,show ¬h<j-1 by omega]
  have pt:5*(j-1)+5=5*j:=by omega
  cases op with
  | before y x=>rintro ⟨rfl,yp,_,eq,ey,ex⟩
                rw [v] at eq;rw [b] at ex;exact noPre10 x ⟨eq,ex,y,yp,ey⟩
  | after x y=>rintro ⟨rfl,_⟩;omega
  | insert x y=>rintro ⟨_,ax,xy,yb⟩
                exact noMid (a:=atSlot h j) (b:=atSlot h (j+1)) (by omega) ⟨x,y,ax,xy,yb⟩
  | move x=>
    rintro ⟨_,_,pr,hp,hb⟩;rw [v] at pr
    have ex:=hb.resolve_left (by omega);rw [b] at ex
    cases hp with
    | inl jj=>subst j;exact noHead10 x ⟨pr,ex⟩
    | inr px=>rw [p] at px;exact tight pt ⟨pr,px,ex⟩
theorem stopTail {N k} (kk:7≤k) (room:N<5*k+2) (op:Act):¬admits N k k k op:=by
  have a:atSlot k k=5*k:=by simp [atSlot]
  have p:atSlot k (k-1)=5*(k-1):=by simp [atSlot,show ¬k<k-1 by omega]
  have pt:5*(k-1)+5=5*k:=by omega
  cases op with
  | before y x=>rintro ⟨h,_⟩;omega
  | after x y=>rintro ⟨_,yn,eq,px,xy⟩;rw [a] at eq;rw [p] at px
               exact noLastExt pt (by omega) ⟨x,y,eq,px,xy,yn⟩
  | move x=>rintro ⟨_,xn,pr,pp,_⟩;rw [a] at pr
            exact noLast pt room xn ⟨pr,p ▸ pp.resolve_left (by omega)⟩
  | insert x y=>rintro ⟨h,_⟩;omega
theorem tailChoice {N k} (kk:7≤k) (lo:5*k+2≤N) (hi:N<5*k+5):
    admits N k k k (.move (5*k+2)) ∧
    (∀op,admits N k k k op → ∃x,op=.move x ∧ 5*k+2≤x):=by
  have a:atSlot k k=5*k:=by simp [atSlot]
  have p:atSlot k (k-1)=5*(k-1):=by simp [atSlot,show ¬k<k-1 by omega]
  have pt:5*(k-1)+5=5*k:=by omega
  have v:=firstLast pt (by omega)
  refine ⟨⟨by omega,lo,a ▸ v.1.1,Or.inr (p ▸ v.1.2),Or.inl rfl⟩,?_⟩
  intro op yes
  cases op with
  | before y x=>have t:=yes.1;omega
  | after x y=>obtain ⟨_,yn,eq,px,xy⟩:=yes;rw [a] at eq;rw [p] at px
               exact False.elim (noLastExt pt hi ⟨x,y,eq,px,xy,yn⟩)
  | move x=>obtain ⟨_,_,pr,pp,_⟩:=yes;rw [a] at pr
            exact ⟨_,rfl,v.2 x pr (p ▸ pp.resolve_left (by omega))⟩
  | insert x y=>have z:=yes.1;omega
theorem middleChoice {N k h} (h2:2≤h) (hk:h<k) (cap:5*k+2≤N) (op:Act):
    admits N k h h op ↔ op=.move (5*h+2):=by
  have a:atSlot h h=5*h:=by simp [atSlot]
  have p:atSlot h (h-1)=5*(h-1):=by simp [atSlot,show ¬h<h-1 by omega]
  have b:atSlot h (h+1)=5*h+7:=by simp [atSlot,Nat.mul_succ]
  have pt:5*(h-1)+5=5*h:=by omega
  have rel (x):takeSlot (5*(h-1)) (5*h) (5*h+7) x ↔ x=5*h+2:=release pt (by omega)
  constructor
  · intro yes;cases op with
    | before y x=>have z:=yes.1;omega
    | after x y=>have z:=yes.1;omega
    | insert x y=>obtain ⟨_,ax,xy,yb⟩:=yes
                  exact False.elim (noMid (a:=atSlot h h) (b:=atSlot h (h+1)) (by omega) ⟨x,y,ax,xy,yb⟩)
    | move x=>obtain ⟨_,_,pr,pp,bb⟩:=yes
              rw [a] at pr
              exact congrArg Act.move ((rel x).mp ⟨pr,p ▸ pp.resolve_left (by omega),b ▸ bb.resolve_left (by omega)⟩)
  · rintro rfl;obtain ⟨pr,pp,bb⟩:=(rel _).mpr rfl
    exact ⟨by omega,by omega,a ▸ pr,Or.inr (p ▸ pp),Or.inr (b ▸ bb)⟩
theorem headChoice {N k} (k7:7≤k) (room:5*k+2≤N) (y x:Nat):
    admits N k 1 1 (.before y x) ↔ y=2 ∧ x=7:=by
  constructor
  · rintro ⟨_,pos,_,eq,ey,ex⟩
    have xx:= (pre12 x).mp ⟨eq,ex,y,pos,ey⟩;subst x;exact ⟨firstPre _ pos ey,rfl⟩
  · rintro ⟨rfl,rfl⟩;exact ⟨rfl,by decide,by omega,by decide,by decide,by decide⟩
theorem replacement {h j:Nat} (h0:0<h):
    atSlot (h-1) j=if j=h then atSlot h j+2 else atSlot h j:=by
  unfold atSlot;split_ifs <;> omega
theorem waves (m:Nat):
    let N:=42+10*m;let k:=8+2*m
    (∀ j,0<j → j<k → ∀op,¬admits N k k j op) ∧
    admits N k k k (.move (5*k+2)) ∧
    (∀h,2≤h → h<k → (∀j,0<j → j<h → ∀op,¬admits N k h j op) ∧
          ∀op,admits N k h h op ↔ op=.move (5*h+2)) ∧
    admits N k 1 1 (.before 2 7) ∧ k-1=7+2*m:=by
  dsimp only
  refine ⟨fun _ pos hk=>clearLeft hk (by omega) pos,(tailChoice (by omega) (by omega) (by omega)).1,?_,
    (headChoice (by omega) (by omega) 2 7).mpr ⟨rfl,rfl⟩,by omega⟩
  intro h lo hi;exact ⟨fun _ pos jh=>clearLeft jh (by omega) pos,middleChoice lo hi (by omega)⟩
#print axioms waves
end Phase.Wave
