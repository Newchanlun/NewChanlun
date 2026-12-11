import Slack
namespace Phase.Index
/- 正中心 i (从 1 起)，1..14 为高带，15 起为低带。 -/
def val (i:Nat):Nat:=(if i%2=0 then 1 else 0)+(if i<15 then 1 else 0)
abbrev edge (i j:Nat):Prop:=i+5≤j ∧ i%2≠j%2 ∧ ¬(i<15 ∧ 15≤j ∧ i%2=1)
abbrev eqv (x a:Nat):Prop:=x%2=a%2 ∧ val x=val a
abbrev prefer (x a:Nat):Prop:=x%2=a%2 ∧
   ((if a%2=0 then val a<val x else val x<val a) ∨ (val x=val a ∧ a<x))
def pre (b x:Nat):Prop:=eqv x 5 ∧ edge x b ∧ ∃y,0<y ∧ edge y x
def mid (a b:Nat):Prop:=∃x y,edge a x ∧ edge x y ∧ edge y b
def lastExt (p t N:Nat):Prop:=∃x y,eqv x t ∧ edge p x ∧ edge x y ∧ y≤N
def takeSlot (p a b x:Nat):Prop:=prefer x a ∧ edge p x ∧ edge x b
macro "geom" : tactic => `(tactic| (simp only [val,edge,eqv,prefer] at *; split_ifs at * <;> omega))
theorem noMid {a b:Nat} (n:b<a+15):¬mid a b:=by rintro ⟨x,y,ax,xy,yb⟩;simp only [edge] at *;omega
theorem noPre10 (x:Nat):¬pre 10 x:=by rintro ⟨_,q,y,yp,e⟩;simp only [edge] at *;omega
theorem noHead10 (x:Nat):¬(prefer x 5 ∧ edge x 10):=by rintro ⟨p,e⟩;geom
theorem pre12 (x:Nat):pre 12 x ↔ x=7:=by
  constructor
  · rintro ⟨s,e,y,yp,ey⟩;geom
  · rintro rfl;exact ⟨by decide,by decide,2,by decide,by decide⟩
theorem firstPre (y:Nat) (pos:0<y) (e:edge y 7):y=2:=by simp only [edge] at *;omega
theorem tight {p t x:Nat} (pt:p+5=t):¬takeSlot p t (t+5) x:=by
  rintro ⟨pr,ex,xe⟩;geom
theorem release {p t x:Nat} (pt:p+5=t) (z:t=10 ∨ t=15 ∨ 20≤t):
    takeSlot p t (t+7) x ↔ x=t+2:=by
  constructor
  · rintro ⟨pr,e,f⟩;geom
  · rintro rfl;unfold takeSlot
    rcases z with rfl|rfl|lt
    · have :p=5:=by omega
      subst p;decide
    · have :p=10:=by omega
      subst p;decide
    · have hp:15≤p:=by omega
      geom
theorem noLastExt {p t N:Nat} (pt:p+5=t) (r:N<t+5):¬lastExt p t N:=by
  rintro ⟨x,y,_,px,xy,yn⟩;simp only [edge] at *;omega
theorem noLast {p t x N:Nat} (pt:p+5=t) (r:N<t+2) (xn:x≤N):
    ¬(prefer x t ∧ edge p x):=by rintro ⟨pr,ex⟩;geom
theorem firstLast {p t:Nat} (pt:p+5=t) (tp:20≤t):
    (prefer (t+2) t ∧ edge p (t+2)) ∧
      ∀x,prefer x t → edge p x → t+2≤x:=by
  constructor
  · have hp:15≤p:=by omega
    geom
  · intro x pr ex;geom
theorem shiftCount (N:Nat) (deep:37≤N):
    7≤N/5 ∧ (N%5≥2 → (N/5-1)+5≤2*N^2+1):=by
  have h:N≤N*N:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left N (show 1≤N by omega)
  simp only [pow_two];omega
end Phase.Index
