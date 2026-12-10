import Result
open Chan.Defs Chan.Defs.Alt Scratch.WF1M9RevLive R2.StreamDepth
namespace R2.RowZero
private theorem pairsSnoc (pref:List Nat) (x y:Nat) :
 pairs (pref++[x,y])=pairs (pref++[x])++[(x,y)] := by
 induction pref with
 | nil=>rfl
 | cons a t ih=>
   cases t with
   | nil=>rfl
   | cons b t=>
     change (a,b)::pairs ((b::t)++[x,y])=(a,b)::(pairs ((b::t)++[x])++[(x,y)])
     rw [ih]
private theorem allMarks (s:Cursor ℚ) : readPairs s=pairs (marksOf s) := by
 cases s with
 | mk off starts p=>cases starts <;> rfl
theorem eventStep (K:Option Nat) (s:Cursor ℚ) (a:Seg ℚ) :
 readPairs (feed K s a)=readPairs s++(emitted s (feed K s a)).toList := by
 rw [allMarks,allMarks];unfold feed
 cases e:s.pending with
 | none=>simp [emitted]
 | some cell=>
   rcases cell with ⟨buf,seed⟩;dsimp only
   split
   · have lt:s.off<s.off+(buf++[a]).length:=by simp
     simp only [emitted,lt,ite_true,Option.toList_some,marksOf,List.reverse_cons,List.append_assoc,
       List.singleton_append]
     exact pairsSnoc _ _ _
   · split <;> simp [emitted,marksOf]
/-- 每一笔只交付新增的块身份，不需要重新物化全部切点。 -/
theorem priceEvent (h:List ℚ) (v:ℚ) :
 reader.val.confirmedOn 0 (h++[v])=reader.val.confirmedOn 0 h++
   (emitted (fromPrices h).row (addPrice (fromPrices h) v).row).toList := by
 have full (l:List ℚ): readPairs (fromPrices l).row=reader.val.confirmedOn 0 l := by
   simpa using row0AtEveryPrefix l l.length
 rw [←full,←full,continued]
 unfold addPrice ingest
 dsimp only
 cases ev:(R2.IncrementalTicks.emit (fromPrices h).tail (point v (fromPrices h).seen)).2 with
 | none=>simp [emitted]
 | some a=>exact eventStep _ _ _
#print axioms priceEvent
end R2.RowZero
