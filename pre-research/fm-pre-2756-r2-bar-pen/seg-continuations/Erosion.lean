import Repair
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec
namespace R2.Future
universe u
variable {P:Type u} [LinearOrder P]
abbrev rawEdge (r:PenRule) (bars:List (K P)) (a b:Fr P):Bool:=decide (ValidPenPair r bars a b)
abbrev repairAt (r:PenRule) (tie:PenTiePolicy) (bars:List (K P)):=penPivots.penRepair tie (rawEdge r bars) (scanLocalFractals bars)
theorem unplug (tie:PenTiePolicy) (e:Fr P→Fr P→Bool) (data:List (Fr P)) (prior:Option (Fr P)) (a b:Fr P)
 (tail:List (Fr P)) (k:Option (List (Fr P))) (z:slot tie e data prior a b tail k=none):
 k=none ∧ ∀t' k',slot tie e data prior a b t' k'=k':=by
 cases g:beforeChoice e data prior a b with
 | some pair=>rcases pair with ⟨_,_⟩;simp [slot,g] at z
 | none=>
   cases h:preferChoice tie e data prior a b with
   | some p=>simp [slot,g,h] at z
   | none=>cases j:midChoice e data a b with
           | some pair=>rcases pair with ⟨_,_⟩;simp [slot,g,h,j] at z
           | none=>simpa [slot,g,h,j] using z
/-- 一个真实饱和修补步，至多越过原已饱和公共前缀的最后一个端点。右边旧尾/新尾均任意。 -/
theorem onePass (r:PenRule) (tie:PenTiePolicy) (bars rest:List (K P)) (common:List (Fr P))
 (prior:Option (Fr P)) (oldTail newTail ys:List (Fr P))
 (past:∀a∈common,a∈scanLocalFractals bars)
 (clear:repairAt r tie bars prior (common++oldTail)=none)
 (next:repairAt r tie (bars++rest) prior (common++newTail)=some ys):
 common.dropLast <+: ys:=by
 match common with
 | []|[_]=>simp
 | a::b::left=>
   simp only [List.cons_append] at clear next
   unfold repairAt at clear next
   rw [fullSlot] at clear next
   obtain ⟨back,ok⟩:=unplug _ _ _ _ _ _ _ _ clear
   simp only [Option.map_eq_none_iff] at back
   unfold rawEdge at next
   rw [stableSlotRaw r tie bars rest _ a b (past _ (by simp)) (past _ (by simp)) _ _,ok] at next
   obtain ⟨z,ez,rfl⟩:=Option.map_eq_some_iff.mp next
   obtain ⟨tail,eq⟩:=onePass r tie bars rest (b::left) (some a) oldTail newTail z (fun x hx=>past x (by simp [hx])) back ez
   exact ⟨tail,by simp only [List.dropLast_cons_cons,List.cons_append,eq]⟩
termination_by common.length
def abrade {A:Type u}:Nat→List A→List A
 | 0,l=>l
 | n+1,l=>abrade n l.dropLast
theorem wear {A:Type u} (n:Nat) (xs:List A):abrade n xs<+:xs:=by
 induction n generalizing xs with
 | zero=>simp [abrade]
 | succ n ih=>exact (ih xs.dropLast).trans (List.dropLast_prefix ..)
theorem sizeAbrade {A:Type u} (n:Nat) (xs:List A):(abrade n xs).length=xs.length-n:=by
 induction n generalizing xs with
 | zero=>simp [abrade]
 | succ n ih=>simp only [abrade,ih,List.length_dropLast];omega
/-- 原算法按任意燃料运行。若原图的修补确已停住，且新候选链共用其前 m 个旧端点，
    对任意 q 次燃料，至多有 q 个公共前缀尾部位置失去保护（不是说总共只改 q 个端点）。 -/
theorem manyPass (r:PenRule) (tie:PenTiePolicy) (bars rest:List (K P)) (fuel:Nat) (common oldTail freshTail:List (Fr P))
 (past:∀a∈common,a∈scanLocalFractals bars)
 (clear:repairAt r tie bars none (common++oldTail)=none):
 abrade fuel common <+: penPivots.saturatePivots tie (rawEdge r (bars++rest)) (scanLocalFractals (bars++rest)) fuel (common++freshTail):=by
 induction fuel generalizing common oldTail freshTail with
 | zero=>simp [abrade,penPivots.saturatePivots]
 | succ n ih=>
   rw [penPivots.saturatePivots]
   split
   · exact (wear _ _).trans ⟨freshTail,rfl⟩
   · rename_i ys e
     obtain ⟨s,eq⟩:=onePass r tie bars rest common none oldTail freshTail ys past clear e
     obtain ⟨extra,h⟩ : common.dropLast <+: common := List.dropLast_prefix ..
     rw [←eq]
     apply ih common.dropLast (extra++oldTail) s
     · exact fun a mem=>past a ((show common.dropLast <+: common from List.dropLast_prefix ..).subset mem)
     · simpa only [←List.append_assoc,h] using clear
#print axioms onePass
#print axioms manyPass
end R2.Future
