import FiniteRank
open Chan.Defs Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Limits
open R2.CanonDeep R2.Nested R2.ND R2.StreamDepth R2.WholeDeep
namespace R2.FinitePair.AnyGrid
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
theorem hits (l:List ℚ) (j:Nat) (hj:j<l.length):inverse l (j:ℚ)=l[j]:=by
 induction l generalizing j with
 | nil=>simp at hj
 | cons a l ih=>
  cases j with
  | zero=>simpa only [Nat.cast_zero,List.getElem_cons_zero] using zero a l
  | succ j=>
   cases l with
   | nil=>simp at hj
   | cons b l=>
     have jj: j<(b::l).length:=by simpa using hj
     change (if (↑(j+1):ℚ)<1 then _ else inverse (b::l) ((j+1:Nat)-1)) = (b::l)[j]
     have nonneg : (0:ℚ)≤j := by positivity
     have hg : ¬((j:ℚ)+1<1) := by linarith
     simp only [Nat.cast_add,Nat.cast_one,hg,ite_false,add_sub_cancel_right]
     exact ih j jj

theorem fit (hs:List ℚ) {G:Nat} (p:Fin G→ℚ) (hp:StrictMono p) (hg:hs.toFinset.card≤G):
 ∃F:OrderEmb ℚ ℚ,∀v∈hs,∃i:Fin G,F.apply v=p i:=by
 obtain ⟨f,map⟩:=R2.GridRealization.fit hs G hg 0 1 (by decide)
 let l:=List.ofFn p
 have sorted:l.Pairwise (·<·):=by
   apply List.pairwise_iff_getElem.mpr;intro i j hi hj lt
   simpa only [l,List.getElem_ofFn] using hp (show (⟨i,by simpa [l] using hi⟩:Fin G)<⟨j,by simpa [l] using hj⟩ from lt)
 let F:OrderEmb ℚ ℚ:=.strict (fun q=>inverse l (f.apply q)) ((increasing l sorted).comp (Img.mono f))
 refine ⟨F,?_⟩
 intro v hv;obtain ⟨i,eq⟩:=map v hv
 have fit:i.val<l.length:=by simp [l]
 refine ⟨i,?_⟩;change inverse l (f.apply v)=p i
 simp only [zero_add,one_mul] at eq;rw [eq,hits l _ fit];simp [l]
theorem realizes {d G:Nat} (p:Fin G→ℚ) (hp:StrictMono p)
 (hg:(prefixOf theTick (R2.ND.clock d)).toFinset.card≤G):
 ∃(hs:List ℚ)(ss:Nat→Stage ℚ),hs.length=21^d+2 ∧
 (∀v∈hs,∃i:Fin G,v=p i) ∧ (ss d).items.length=1 ∧
 (∀k,k≤d→stageAt (Stage.bottom (closedTicks hs)) k=some (ss k)) ∧
 ∀k,k<d→let n:=21^(d-(k+1))
 SignedRow k n (ss k) ∧ (ss k).ascend .firstSegment (marks n (21^(k+1)))=some (marks n 21,ss (k+1)) ∧
 rise k (ss k)=some (ss (k+1)):=by
 obtain ⟨F,grid⟩:=fit _ p hp hg
 refine ⟨Img.tapeOn F (R2.ND.clock d),Img.snap F d,by simp [Img.tapeOn,R2.ND.clock,prefixOf],?_,
    by simp [Img.snap,st,items],Img.iterate F d,Img.layer F d⟩
 intro v hv;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hv
 exact grid _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
#print axioms realizes
end R2.FinitePair.AnyGrid
