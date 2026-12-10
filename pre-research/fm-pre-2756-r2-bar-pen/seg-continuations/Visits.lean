import Episodes
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec
namespace R2.Future
universe u
variable {P:Type u} [LinearOrder P]
/-- 成桥时刻，depth 数随新头部保留的旧栈帧（包括直接供前驱的那一帧）。 -/
def Visit (r:PenRule) (bs:List (K P)) (cut:Nat) (seen:List (Fr P)) (s:st P) (depth:Nat):Prop:=
 ∃o y back b old,
 y∈seen ∧ o∈scanLocalFractals bs ∧ o.center<cut ∧
 (∀z∈seen,z∈scanLocalFractals bs ∧ cut≤z.center ∧ z.center≤y.center) ∧
 ValidPenPair r bs o y ∧ Shared o b.first.1 ∧
 s=⟨(y,back),[]⟩::b::old ∧ depth=old.length+1
theorem visitLen {r:PenRule} {bs:List (K P)} {cut:Nat} {seen:List (Fr P)} {s:st P} {d:Nat}
 (v:Visit r bs cut seen s d):s.length=d+1:=by
 obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rfl,rfl⟩:=v;rfl
theorem crossingLoss (r:PenRule) (bs:List (K P)) (cut:Nat) (seen more:List (Fr P)) (s:st P) (d:Nat)
 (v:Visit r bs cut seen s d) (shorter:(walk r bs s more).length≤d):Loss r bs cut seen more s:=by
 obtain ⟨o,y,back,b,old,mem,_,lt,order,ed,sh,rfl,rfl⟩:=v
 exact ⟨o,y,back,b,old,mem,lt.le,order,ed,sh,⟨[],[],rfl⟩,by
   rintro ⟨front,alt,eq⟩;change walk r bs _ more=_ at eq
   rw [eq,List.length_append] at shorter;simp at shorter;omega⟩
/-- 每组块都沿同一批量解析器接前一状态；记录的到访比上一次严格靠栈底，不要求预知或假设中间有新高/新低。 -/
def Descends (r:PenRule) (bs:List (K P)) (cut:Nat):
 List (Fr P)→st P→Nat→List (List (Fr P))→Prop
 | _,_,_,[]=>True
 | seen,s,d,xs::rest=>
  ∃d',d'<d ∧ Visit r bs cut (seen++xs) (walk r bs s xs) d' ∧
  Descends r bs cut (seen++xs) (walk r bs s xs) d' rest
theorem deeperCount (n:Nat) (r:PenRule) (bs:List (K (Fin n))) (cut:Nat)
 (seen:List (Fr (Fin n))) (s:st (Fin n)) (d:Nat) (visits:List (List (Fr (Fin n))))
 (first:Visit r bs cut seen s d) (next:Descends r bs cut seen s d visits):
 visits.length+(prices seen).card≤n:=by
 induction visits generalizing seen s d with
 | nil=>simpa using Finset.card_le_univ (prices seen)
 | cons xs t ih=>
   obtain ⟨d',lt,hit,cont⟩:=next
   have diff:=crossingLoss r bs cut seen xs s d first (by rw [visitLen hit];omega)
   have grow:=grows r bs cut seen [] xs s (by simpa using diff)
   simp only [List.append_nil] at grow
   have bound:=ih _ _ d' hit cont
   simp only [List.length_cons];omega
theorem atMost (n:Nat) (r:PenRule) (bs:List (K (Fin n))) (cut:Nat)
 (seen:List (Fr (Fin n))) (s:st (Fin n)) (d:Nat) (visits:List (List (Fr (Fin n))))
 (first:Visit r bs cut seen s d) (next:Descends r bs cut seen s d visits):
 visits.length+1≤n:=by
 have bound:=deeperCount n r bs cut seen s d visits first next
 obtain ⟨_,y,_,_,_,mem,_⟩:=first
 have pos:=Finset.card_pos.mpr (show (prices seen).Nonempty from ⟨y.extreme,by simp [prices];exact ⟨y,mem,rfl⟩⟩)
 omega
#print axioms deeperCount
#print axioms atMost
end R2.Future
