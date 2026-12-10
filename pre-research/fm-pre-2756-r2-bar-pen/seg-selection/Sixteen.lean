import Stack
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec
namespace R2.Binary
set_option maxRecDepth 2000
-- 重复的有限符号步共用一组化简引理。
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
theorem first16 (f:Fin 16→Fr) (ed:Fr→Fr→Bool)
 (hk:∀i j,(f i).kind=(f j).kind ↔ i.val%2=j.val%2)
 (he:∀i j,ed (f i) (f j)=decide (i.val%2≠j.val%2 ∧ i.val+4≤j.val)):
 let first:List Fr:=[f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10,f 11,f 12,f 13,f 14,f 15]
 (first.foldl (penPivots.stepPivots ed) []).length=4:=by
 let s0:List C:=[]
 let s1:List C:=[⟨(f 0,[]),[]⟩]
 let s2:List C:=[⟨(f 0,[]),[]⟩]
 let s3:List C:=[⟨(f 0,[]),[(f 2,[])]⟩]
 let s4:List C:=[⟨(f 0,[]),[(f 2,[])]⟩]
 let s5:List C:=[⟨(f 0,[]),[(f 4,[]),(f 2,[])]⟩]
 let s6:List C:=[⟨(f 5,[f 0]),[]⟩,⟨(f 0,[]),[(f 4,[]),(f 2,[])]⟩]
 let s7:List C:=[⟨(f 5,[f 0]),[]⟩,⟨(f 0,[]),[(f 4,[]),(f 2,[])]⟩]
 let s8:List C:=[⟨(f 5,[f 0]),[(f 7,[f 0])]⟩,⟨(f 0,[]),[(f 4,[]),(f 2,[])]⟩]
 let s9:List C:=[⟨(f 5,[f 0]),[(f 7,[f 0])]⟩,⟨(f 0,[]),[(f 4,[]),(f 2,[])]⟩]
 let s10:List C:=[⟨(f 5,[f 0]),[(f 9,[f 0]),(f 7,[f 0])]⟩,⟨(f 0,[]),[(f 4,[]),(f 2,[])]⟩]
 let s11:List C:=[⟨(f 10,[f 5,f 0]),[]⟩,⟨(f 5,[f 0]),[(f 9,[f 0]),(f 7,[f 0])]⟩,⟨(f 0,[]),[(f 4,[]),(f 2,[])]⟩]
 let s12:List C:=[⟨(f 10,[f 5,f 0]),[]⟩,⟨(f 5,[f 0]),[(f 9,[f 0]),(f 7,[f 0])]⟩,⟨(f 0,[]),[(f 4,[]),(f 2,[])]⟩]
 let s13:List C:=[⟨(f 10,[f 5,f 0]),[(f 12,[f 5,f 0])]⟩,⟨(f 5,[f 0]),[(f 9,[f 0]),(f 7,[f 0])]⟩,⟨(f 0,[]),[(f 4,[]),(f 2,[])]⟩]
 let s14:List C:=[⟨(f 10,[f 5,f 0]),[(f 12,[f 5,f 0])]⟩,⟨(f 5,[f 0]),[(f 9,[f 0]),(f 7,[f 0])]⟩,⟨(f 0,[]),[(f 4,[]),(f 2,[])]⟩]
 let s15:List C:=[⟨(f 10,[f 5,f 0]),[(f 14,[f 5,f 0]),(f 12,[f 5,f 0])]⟩,⟨(f 5,[f 0]),[(f 9,[f 0]),(f 7,[f 0])]⟩,⟨(f 0,[]),[(f 4,[]),(f 2,[])]⟩]
 let s16:List C:=[⟨(f 15,[f 10,f 5,f 0]),[]⟩,⟨(f 10,[f 5,f 0]),[(f 14,[f 5,f 0]),(f 12,[f 5,f 0])]⟩,⟨(f 5,[f 0]),[(f 9,[f 0]),(f 7,[f 0])]⟩,⟨(f 0,[]),[(f 4,[]),(f 2,[])]⟩]
 have t0:penPivots.stepPivots ed s0 (f 0)=s1:=by
   simp [s0,s1,penPivots.stepPivots,penPivots.linkPivot,eqKind,noRewind,he,hk,List.filter] <;> decide
 have t1:penPivots.stepPivots ed s1 (f 1)=s2:=by
   simp [s1,s2,penPivots.stepPivots,penPivots.linkPivot,eqKind,noRewind,he,hk,List.filter] <;> decide
 have t2:penPivots.stepPivots ed s2 (f 2)=s3:=by
   simp [s2,s3,penPivots.stepPivots,penPivots.linkPivot,eqKind,noRewind,he,hk,List.filter] <;> decide
 have t3:penPivots.stepPivots ed s3 (f 3)=s4:=by
   simp [s3,s4,penPivots.stepPivots,penPivots.linkPivot,eqKind,noRewind,he,hk,List.filter] <;> decide
 have t4:penPivots.stepPivots ed s4 (f 4)=s5:=by
   simp [s4,s5,penPivots.stepPivots,penPivots.linkPivot,eqKind,noRewind,he,hk,List.filter] <;> decide
 have t5:penPivots.stepPivots ed s5 (f 5)=s6:=by
   simp [s5,s6,penPivots.stepPivots,penPivots.linkPivot,eqKind,noRewind,he,hk,List.filter] <;> decide
 have t6:penPivots.stepPivots ed s6 (f 6)=s7:=by
   simp [s6,s7,penPivots.stepPivots,penPivots.linkPivot,eqKind,noRewind,he,hk,List.filter] <;> decide
 have t7:penPivots.stepPivots ed s7 (f 7)=s8:=by
   simp [s7,s8,penPivots.stepPivots,penPivots.linkPivot,eqKind,noRewind,he,hk,List.filter] <;> decide
 have t8:penPivots.stepPivots ed s8 (f 8)=s9:=by
   simp [s8,s9,penPivots.stepPivots,penPivots.linkPivot,eqKind,noRewind,he,hk,List.filter] <;> decide
 have t9:penPivots.stepPivots ed s9 (f 9)=s10:=by
   simp [s9,s10,penPivots.stepPivots,penPivots.linkPivot,eqKind,noRewind,he,hk,List.filter] <;> decide
 have t10:penPivots.stepPivots ed s10 (f 10)=s11:=by
   simp [s10,s11,penPivots.stepPivots,penPivots.linkPivot,eqKind,noRewind,he,hk,List.filter] <;> decide
 have t11:penPivots.stepPivots ed s11 (f 11)=s12:=by
   simp [s11,s12,penPivots.stepPivots,penPivots.linkPivot,eqKind,noRewind,he,hk,List.filter] <;> decide
 have t12:penPivots.stepPivots ed s12 (f 12)=s13:=by
   simp [s12,s13,penPivots.stepPivots,penPivots.linkPivot,eqKind,noRewind,he,hk,List.filter] <;> decide
 have t13:penPivots.stepPivots ed s13 (f 13)=s14:=by
   simp [s13,s14,penPivots.stepPivots,penPivots.linkPivot,eqKind,noRewind,he,hk,List.filter] <;> decide
 have t14:penPivots.stepPivots ed s14 (f 14)=s15:=by
   simp [s14,s15,penPivots.stepPivots,penPivots.linkPivot,eqKind,noRewind,he,hk,List.filter] <;> decide
 have t15:penPivots.stepPivots ed s15 (f 15)=s16:=by
   simp [s15,s16,penPivots.stepPivots,penPivots.linkPivot,eqKind,noRewind,he,hk,List.filter] <;> decide
 change (((_ : List Fr).foldl (penPivots.stepPivots ed) s0)).length=4
 simp only [List.foldl_cons,List.foldl_nil,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15]
 rfl
end R2.Binary
