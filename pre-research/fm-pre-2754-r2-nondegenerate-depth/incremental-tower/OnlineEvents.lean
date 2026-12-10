import PricesTower
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level R2.StreamDepth Scratch.WF1M9RevLive
namespace R2.IncTower
variable {P:Type} [LinearOrder P]
def gain (s t:Cell P):Option (Nat×Nat):=if s.cur.off<t.cur.off then some (s.endsRev.headD 0,t.endsRev.headD 0) else none
def delta (s t:List (Cell P)) (k:Nat):Option (Nat×Nat):=do
 let a←s[k]?
 let b←t[k]?
 gain a b
private theorem addLabel (ys:List Nat) (v:Nat):pairs (0::(v::ys).reverse)=pairs (0::ys.reverse)++[(ys.headD 0,v)] := by
 cases ys with
 | nil=>rfl
 | cons a t=>
   simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.headD_cons]
   exact R2.RowOne.pairsSnoc (0::t.reverse) a v
private theorem asLabels (s:Cell P):pairs ((read s).getD [])=pairs (labels s):=by
 cases s with | mk cur e=>cases e <;> rfl
private theorem localEvent (K:Option Nat) (s:Cell P) (x:Token P):
 let t:=(pass K s x).1
 pairs ((read t).getD [])=pairs ((read s).getD [])++(gain s t).toList := by
 simp only [asLabels]
 by_cases hit:s.cur.off<(R2.RowZero.feed K s.cur x.1).off
 · cases v:R2.RowOne.front s.cur x.1 with
   | none=>simp [pass,hit,v,gain]
   | some c=>simp only [pass,hit,ite_true,v,gain,Option.toList_some,List.headD_cons];exact addLabel _ _
 · simp [pass,hit,gain,labels]
theorem noneSame (s:List (Cell P)) (k:Nat):delta s s k=none:=by
 cases e:s[k]? <;> simp [delta,e,gain]
theorem eventPulse (K:Option Nat) (s:List (Cell ℚ)) (x:Token ℚ) (k:Nat):
 ids (pulse K s x) k=ids s k++(delta s (pulse K s x) k).toList := by
 induction s generalizing K x k with
 | nil=>simp [pulse,ids,line,delta,pairs]
 | cons a rest ih=>
   cases p:pass K a x with
   | mk t e=>
     have hh:=localEvent K a x;rw [p] at hh;dsimp only at hh
     cases e with
     | none=>
       cases k with
       | zero=>simpa [pulse,p,ids,line,delta] using hh
       | succ k=>simpa [pulse,p,ids,line,delta] using (show ids rest k=ids rest k++(delta rest rest k).toList by simp [noneSame])
     | some b=>
       cases k with
       | zero=>simpa [pulse,p,ids,line,delta] using hh
       | succ k=>simpa [pulse,p,ids,line,delta] using ih none b k
theorem quoteEvent (d k:Nat) (h:List ℚ) (v:ℚ) :
 ids (push (observe d h) v).cells k=ids (observe d h).cells k++
   (delta (observe d h).cells (push (observe d h) v).cells k).toList := by
 cases e:(R2.IncrementalTicks.emit (observe d h).tail (point v (observe d h).seen)).2 with
 | none=>simp [push,takeTick,e,noneSame]
 | some a=>simpa [push,takeTick,e] using eventPulse (some 19) (observe d h).cells (a,(observe d h).sealed+1) k
theorem batchEvent (d k:Nat) (hk:k<d) (h:List ℚ) (v:ℚ):
 reader.val.confirmedOn k (h++[v])=reader.val.confirmedOn k h++
   (delta (observe d h).cells (push (observe d h) v).cells k).toList := by
 have f (p:List ℚ):ids (observe d p).cells k=reader.val.confirmedOn k p:=by simpa using idsEveryPrefix d k hk p p.length
 rw [←f,←f,snoc];exact quoteEvent d k h v
#print axioms batchEvent
end R2.IncTower
