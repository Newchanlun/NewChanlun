import Bounded
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Card

open Chan.Defs.Path
namespace R2.GridRealization
/-- 相邻样点之间作线性插值，两端继续以正斜率外推。相等报价从一开始就只留一个。 -/
def ladder : List ℚ → ℚ → ℚ
 | [],x=>x
 | [a],x=>x-a
 | a::b::l,x=>if x<b then (x-a)/(b-a) else 1+ladder (b::l) x
theorem anchor (a:ℚ) (l:List ℚ) (hs:(a::l).Pairwise (·<·)) : ladder (a::l) a=0 := by
 cases l with
 | nil=>simp [ladder]
 | cons b l=>have ab : a<b := (List.pairwise_cons.mp hs).1 b List.mem_cons_self
             simp [ladder,ab]
theorem monotone (l:List ℚ) (hs:l.Pairwise (·<·)) : StrictMono (ladder l) := by
 induction l with
 | nil=>exact fun _ _ h=>h
 | cons a l ih=>
   cases l with
   | nil=>intro x y xy;simpa [ladder] using xy
   | cons b l=>
     have ab:a<b:=(List.pairwise_cons.mp hs).1 b List.mem_cons_self
     have bs:=(List.pairwise_cons.mp hs).2
     have mono:=ih bs
     have za:=anchor b l bs
     intro x y xy
     by_cases hx:x<b <;> by_cases hy:y<b
     · simp only [ladder,ite_eq_left hx,ite_eq_left hy]
       exact (div_lt_div_iff_of_pos_right (sub_pos.mpr ab)).mpr (by linarith)
     · simp only [ladder,ite_eq_left hx,ite_eq_right hy]
       have low:(x-a)/(b-a)<1 := (div_lt_one (sub_pos.mpr ab)).mpr (by linarith)
       have up:=mono.monotone (le_of_not_gt hy)
       linarith
     · exact False.elim (hx (xy.trans hy))
     · simpa only [ladder,ite_eq_right hx,ite_eq_right hy,add_lt_add_iff_left] using mono xy
theorem ranks (l:List ℚ) (hs:l.Pairwise (·<·)) : ∀ x∈l,∃ j:Nat,j<l.length ∧ ladder l x=j := by
 induction l with
 | nil=>simp
 | cons a l ih=>
   intro x hx
   rcases List.mem_cons.mp hx with rfl|hx
   · exact ⟨0,by simp,by simpa using anchor _ _ hs⟩
   · cases l with
     | nil=>simp at hx
     | cons b l=>
       have bs:=(List.pairwise_cons.mp hs).2
       obtain ⟨j,hj,eq⟩:=ih bs x hx
       have bx : b≤x := by
         rcases List.mem_cons.mp hx with rfl|hm
         · exact le_rfl
         · exact ((List.pairwise_cons.mp bs).1 _ hm).le
       exact ⟨j+1,by simpa using hj,by simp only [ladder,ite_eq_right (not_lt.mpr bx),eq,Nat.cast_add,Nat.cast_one];ring⟩

/-- 有限样本可嵌入任意指定等距价表，只要档数至少为样本中不同价格的个数。 -/
theorem fit (h:List ℚ) (G:Nat) (hg:h.toFinset.card≤G) (a δ:ℚ) (hd:0<δ) :
 ∃ f:OrderEmb ℚ ℚ,∀ q∈h,∃ i:Fin G,f.apply q=a+δ*(i.val:ℚ) := by
 let l:=h.toFinset.sort
 have hs:l.Pairwise (·<·):=h.toFinset.sortedLT_sort.pairwise
 have hm : StrictMono (fun q=>a+δ*ladder l q) := by
   intro u v huv;exact add_lt_add_right (mul_lt_mul_of_pos_left (monotone l hs huv) hd) a
 refine ⟨.strict _ hm,?_⟩
 intro q hq
 have hq':q∈l:=by simpa [l] using hq
 obtain ⟨j,hj,eq⟩:=ranks l hs q hq'
 have len:l.length = h.toFinset.card := Finset.length_sort _
 refine ⟨⟨j,by omega⟩,?_⟩
 change a+δ*ladder l q=_;rw [eq]

end R2.GridRealization
