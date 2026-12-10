import TickRow
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open R2.CanonDeep
namespace R2.RowZero
variable {P:Type} [LinearOrder P]
def Room (s:Cursor P) := ∀ v u,s.pending=some (v,u)→v.length<19
theorem roomStep (s:Cursor P) (a:Seg P):Room (feed (some 19) s a) := by
 intro v u h;unfold feed at h
 cases e:s.pending with
 | none=>simp [e] at h
 | some cell=>
   rcases cell with ⟨buf,seed⟩;simp only [e] at h
   split at h
   · simp at h;simp [h.1]
   · split at h
     · contradiction
     · rename_i n;simp at h n;rw [←h.1];simp;omega
theorem roomRun (xs:List (Seg P)) : Room (scan (some 19) xs) := by
 have go (s:Cursor P) (hs:Room s) (rest:List (Seg P)) : Room (rest.foldl (feed (some 19)) s) := by
   induction rest generalizing s with | nil=>exact hs | cons a r ih=>exact ih _ (roomStep s a)
 exact go _ (by intro v u h;change some ([],none)=some (v,u) at h;simp at h;simp [h.1]) xs
theorem stopped {K:Option Nat} {s:Cursor P} (hn:s.pending=none) (more:List (Seg P)) :
 more.foldl (feed K) s=s := by
 induction more with | nil=>rfl | cons a m ih=>simpa [feed,hn] using ih
/-- 只读游标：每笔是否新发块不必物化历史切点表。 -/
def emitted {P:Type} [LinearOrder P] (s t:Cursor P):Option (Nat×Nat) :=
 if s.off<t.off then some (s.off,t.off) else none
theorem oneAtMost (K:Option Nat) (s:Cursor P) (a:Seg P):
 marksOf (feed K s a)=marksOf s ∨ ∃ j,s.off<j ∧ marksOf (feed K s a)=marksOf s++[j] := by
 unfold feed;cases e:s.pending with
 | none=>exact Or.inl rfl
 | some c=>
   rcases c with ⟨b,u⟩;dsimp only;split
   · right;refine ⟨s.off+(b++[a]).length,by simp,?_⟩;simp [marksOf]
   · split <;> exact Or.inl rfl
#print axioms roomRun
#print axioms oneAtMost
end R2.RowZero
