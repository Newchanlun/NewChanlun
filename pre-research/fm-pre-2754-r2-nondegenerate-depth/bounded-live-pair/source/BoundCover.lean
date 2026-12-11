import BoundFlow
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Order Chan.Defs.Path Chan.Defs.Limits
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws ChanLab.Tower
open R2.CanonDeep R2.StreamDepth R2.Nested R2.ND R2.Delayed R2.Whole R2.WholeDeep R2.LivePair
open R2.Directional R2.Interval R2.AllDepth
namespace R2.Bounded
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
theorem cutCap {n x:Nat} (hx:x∈bounds n) : x≤21*n := by
 obtain ⟨j,hj,rfl⟩:=List.getElem_of_mem hx
 simp only [bounds,vl_len] at hj
 simp only [bounds,vl_get,cut];split <;> omega
theorem cutEnd (n:Nat):21*n∈bounds n := by
 have hi:2*n<(bounds n).length:=by simp [bounds]
 simpa only [bounds,vl_get,evenCut] using List.getElem_mem (l:=bounds n) hi
theorem exactCuts (t:Lane) (m h k:Nat) (hh:0<h) :
 R2.Whole.marks rule k (line t m h).items =
 bounds (m/21) ++ (if 10≤m%21 then [21*(m/21)+10] else []) := by
 let n:=m/21
 have small:21*n≤m:=by dsimp [n];omega
 have big:m<21*(n+1):=by dsimp [n];omega
 rw [levelCoords]
 change R2.Whole.marks rule 0 (line t m h).items=_
 rw [marksRestrict (linePre t h (Nat.le_of_lt big)),lineConf t (n+1) h 0 hh]
 have len:(line t m h).items.length=m:=by simp [line,st,items] 
 rw [len]
 have extend:bounds (n+1)=bounds n++[21*n+10,21*(n+1)] := by
   unfold bounds
   rw [show 2*(n+1)+1=(2*n+1)+1+1 by omega,vl_end,vl_end,oddCut,
     show 2*n+1+1=2*(n+1) by omega,evenCut,List.append_assoc]
   rfl
 rw [extend,List.filter_append,List.filter_eq_self.mpr (fun x hx=>decide_eq_true ((cutCap hx).trans small))]
 by_cases e:10≤m%21
 · have incl:21*n+10≤m:=by dsimp [n];omega
   simp [e,incl,not_le.mpr big];exact ⟨rfl,rfl⟩
 · have excl:¬21*n+10≤m:=by dsimp [n];omega
   simp [e,excl,not_le.mpr big];rfl
/-- 完整实收行全部由二子块覆盖，需要末段已确认、已确认子数为偶数。
    在这族行情，两项同时成立恰在 21 的倍数；非空时 lineSigned 给实际充分性。 -/
theorem pairableEnds (t:Lane) (m h k:Nat) (hh:0<h) :
 let ms:=R2.Whole.marks rule k (line t m h).items
 (m∈ms ∧ ∃j,ms.length=2*j+1) ↔ m%21=0 := by
 intro ms;dsimp only [ms];rw [exactCuts t m h k hh]
 by_cases e:10≤m%21
 · simp only [e,ite_true,List.length_append,bounds,vl_len,List.length_cons,List.length_nil] 
   omega
 · simp only [e,ite_false,List.append_nil]
   constructor
   · rintro ⟨mem,_⟩
     have := cutCap mem;omega
   · intro z
     exact ⟨by simpa only [show 21*(m/21)=m by omega] using cutEnd (m/21),m/21,vl_len ..⟩
#print axioms exactCuts
#print axioms pairableEnds
end R2.Bounded
