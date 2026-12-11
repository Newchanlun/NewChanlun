import NormalForm
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.TernObs.Market
namespace QuietForm
def flip (a:B):B:=if a=A then C1 else A
def weave (n:Nat) (a:B):List B:=match n with
 | 0=>[]
 | n+1=>a::weave n (flip a)
theorem target {a b:B} (z:Zig a b):b=flip a:=by
  rcases z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
theorem decodeZ (l:List B) (ch:l.IsChain Zig):
    weave l.length (l.head?.getD A)=l:=by
  match l with
  | []|[_]=>rfl
  | a::b::t=>
    have ⟨edge,tail⟩:=List.isChain_cons_cons.mp ch
    change a::weave (b::t).length (flip a)=a::b::t
    rw [←target edge];exact congrArg (a::·) (decodeZ (b::t) tail)
structure Key where
 count:Nat
 initial:Option B
 last:Option B
 deriving DecidableEq
def field (post:BarList):Key:=
 ⟨post.dropLast.length,post.dropLast.head?.map MergedBar.range,post.getLast?.map MergedBar.range⟩
def restore (v:Key):List B:=weave v.count (v.initial.getD A)++v.last.toList
theorem decode (post:BarList) (ch:(post.dropLast.map MergedBar.range).IsChain Zig): restore (field post)=post.map MergedBar.range:=by
  have mid:=decodeZ _ ch
  rw [List.length_map,List.head?_map] at mid
  simp only [restore,field]
  rw [mid]
  cases post using List.reverseRecOn with
  | nil=>rfl
  | append_singleton t a _=>simp
def postOf (p:InitIncludePolicy) (h u:List B):BarList:=(norm p (h++u)).drop (stableBars p h).length
theorem reconstruct {p h} (d:Mixed.DeepLow p h) (u:List B) (q:Mixed.out (Mixed.stateAt p h u)=true):
    (norm p (h++u)).map MergedBar.range=(stableBars p h).map MergedBar.range++restore (field (postOf p h u)):=by
  obtain ⟨post,e,_,z⟩:=quietForm d u q
  have cut:postOf p h u=post:=by simp only [postOf,e,List.drop_left]
  rw [cut,decode post z,e,List.map_append]
#print axioms reconstruct
end QuietForm
