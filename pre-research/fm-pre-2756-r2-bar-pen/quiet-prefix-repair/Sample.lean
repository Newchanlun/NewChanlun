import Region
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.TernObs.Market R2.Head.Checked Mixed.Examples
namespace Corridor
def transfer (p:InitIncludePolicy) (tie:PenTiePolicy) (h:List B) (width budget:Nat):Option Mixed.Q:=
 if accept p tie h width budget .hot then some .live
 else if accept p tie h width budget .wait then some (Mixed.encode (Mixed.startAt p h)) else none
theorem transferOK {p tie h k j q} (ok:transfer p tie h k j=some q) (u:List B):
    Mixed.nativeAt p tie (h++u)=Mixed.out (u.foldl Mixed.next q):=by
  unfold transfer at ok
  split at ok
  · rename_i yes;cases ok;exact readout (acceptOK yes) u
  · split at ok
    · rename_i yes;cases ok;exact readout (acceptOK yes) u
    · contradiction
def H:=s 16
def triple:Word:=(R2.Wipe.anchor (base pol H)).take 3
def steps (tie:PenTiePolicy) (bs:Books) (w:Word):Nat→List Word
 | 0=>[w]
 | n+1=>w::(match inside tie bs none w with | none=>[] | some v=>steps tie bs v n)
def centers (w:Word):List Nat:=w.map (·.center)
def script16:List (List Nat):=(steps .preferLater (stableBars pol H) triple 6).map centers
theorem bound:
  transfer pol .preferEarlier H 3 6=some .one ∧ transfer pol .preferLater H 3 6=some .live ∧
  Mixed.admit pol H=none:=by decide +kernel
theorem scriptExample:script16=[[1,6,16],[1,8,16],[3,8,16],[3,10,16],[5,10,16],[5,12,16],[2,7,12,16]]:=by decide +kernel
theorem earlier (u:List B):Mixed.nativeAt pol .preferEarlier (H++u)=Mixed.out (u.foldl Mixed.next .one):=transferOK bound.1 u
theorem later (u:List B):Mixed.nativeAt pol .preferLater (H++u)=false:=(transferOK bound.2.1 u).trans (Mixed.liveLaw u)
theorem exactEarlier (x y:List B):
    (∀v:List B,Mixed.nativeAt pol .preferEarlier ((H++x)++v)=Mixed.nativeAt pol .preferEarlier ((H++y)++v)) ↔
      x.foldl Mixed.next .one=y.foldl Mixed.next .one:=by
  simp only [List.append_assoc,earlier,List.foldl_append];exact Mixed.futureEq _ _
theorem fullReach (q:Mixed.Q):(Mixed.representatives q).foldl Mixed.next .one=q:=Mixed.realized q
#print axioms transferOK
#print axioms scriptExample
#print axioms exactEarlier
#print axioms later
end Corridor
