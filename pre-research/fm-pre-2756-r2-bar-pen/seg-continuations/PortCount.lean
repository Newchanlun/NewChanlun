import Branch
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec
namespace R2.Future
universe u
/-- 固定旧栈，不论新前缀多长，所有成功的深接返回值都在本表。条目是实际的完整前驱串、旧栈尾，不是数字指纹。 -/
noncomputable def exits (n:Nat) (pre:List (K (Fin n))) (old:st (Fin n)):Finset (List (Fr (Fin n)) × st (Fin n)):=by
 classical
 let := Fintype.ofFinite (Key (Fin n))
 exact Finset.univ.biUnion (fun q: (Key (Fin n) × Bool)=>(portal pre old q.1 q.2).toFinset)
theorem exitCount (n:Nat) (pre:List (K (Fin n))) (old:st (Fin n)):
 (exits n pre old).card ≤ 2*(10*(n*n)*(1+n*n)):=by
 classical
 let := Fintype.ofFinite (Key (Fin n))
 unfold exits
 calc
  _ ≤ ∑ q:(Key (Fin n) × Bool), ((portal pre old q.1 q.2).toFinset).card := Finset.card_biUnion_le
  _ ≤ ∑ _: (Key (Fin n) × Bool), 1 := Finset.sum_le_sum (fun x _=>by cases portal pre old x.1 x.2 <;> simp)
  _ ≤ _ := by simpa [Nat.card_eq_fintype_card,Nat.mul_comm 2] using (Nat.mul_le_mul_right 2 (slots n))
theorem allDeep (n:Nat) (pol:InitIncludePolicy) (h:List (Bar (Fin n))) (pre tail:List (K (Fin n))) (eq:norm pol h=pre++tail)
 (front old:st (Fin n)) (w:List (Fr (Fin n))) (t:st (Fin n)) (b:Fr (Fin n))
 (known:Known (fun a=>a∈scanLocalFractals (norm pol h) ∧ a.center≤pre.length) old)
 (mb:b∈scanLocalFractals (norm pol h)) (late:pre.length≤b.center) (small:t.length<old.length)
 (act:plan b.kind (fun a=>decide (ValidPenPair oldPenRule (norm pol h) a b)) (penPivots.equalExtreme b) (penPivots.betterExtreme b) (front++old)=.attach w t):
 (w,t)∈exits n pre old:=by
 classical
 let := Fintype.ofFinite (Key (Fin n))
 obtain ⟨skip,ok⟩:=deepRaw pol h pre tail eq front old w t b known mb late small act
 unfold exits;apply Finset.mem_biUnion.mpr;exact ⟨(query pre.length tail b,skip),Finset.mem_univ _,by simp [ok]⟩
#print axioms allDeep
#print axioms exitCount
end R2.Future
