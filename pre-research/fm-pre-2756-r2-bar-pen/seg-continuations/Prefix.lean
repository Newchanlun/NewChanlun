import Origins
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec Chan.Proofs.KlineBasics
namespace R2.Future
universe u
variable {P:Type u} [LinearOrder P]
theorem endBound (v:K P) (l:List (K P)) (b:Fr P) (mem:b∈endWindow (v::l.reverse)):
 l.length-1≤b.center:=by
 generalize e:l.reverse=r at mem
 have size:=List.length_reverse (as:=l);rw [e] at size
 cases r with
 | nil=>simp [endWindow] at mem
 | cons a t=>cases t with
   | nil=>simp [endWindow] at mem
   | cons z rest=>
     simp only [endWindow,window3,scanFractalsFrom] at mem
     split at mem <;> simp_all [LocalFractal.center]
theorem suffixScan (pre tail:List (K P)):∃extra,
 scanLocalFractals (pre++tail)=scanLocalFractals pre++extra ∧ ∀b∈extra,pre.length-1≤b.center:=by
 induction tail using List.reverseRecOn with
 | nil=>exact ⟨[],by simp,by simp⟩
 | append_singleton l b ih=>
   obtain ⟨z,eq,prop⟩:=ih
   have sn:=scanSnoc (pre++l).reverse b
   simp only [List.reverse_cons,List.reverse_reverse] at sn
   refine ⟨z++endWindow (b::(pre++l).reverse),?_,?_⟩
   · rw [←List.append_assoc,sn,eq,List.append_assoc]
   · intro v hv;rcases List.mem_append.mp hv with h|h
     · exact prop _ h
     · have le:=endBound b (pre++l) v h;simp at le;omega
theorem sameFold (r:PenRule) (pre tail:List (K P)):
 (scanLocalFractals pre).foldl (penPivots.stepPivots (fun a b=>decide (ValidPenPair r (pre++tail) a b))) []=stack r pre:=by
 unfold stack
 apply Chan.Exec.foldRight
 intro x mem a
 have eq: (pre++tail).take pre.length=pre.take pre.length:=by simp
 exact decide_eq_decide.mpr (validPenPair_congr_take r _ _ pre.length a x eq (by simpa [scanLocalFractals] using centerBound 0 pre x mem))
theorem useRaw (pol:InitIncludePolicy) (h t:List (Bar P)):
 let pre:=(norm pol h).dropLast
 let cut:=pre.dropLast
 let full:=norm pol (h++t)
 ∃tail extra,
  full=cut++tail ∧ scanLocalFractals full=scanLocalFractals pre++extra ∧
  stack oldPenRule full=walk oldPenRule full (stack oldPenRule pre) extra ∧
  ∀b∈extra,applied (table cut (stack oldPenRule pre) (query cut.length tail b)) b (stack oldPenRule pre)=
    penPivots.stepPivots (fun a x=>decide (ValidPenPair oldPenRule full a x)) (stack oldPenRule pre) b:=by
 dsimp only
 let pre:=(norm pol h).dropLast
 let full:=norm pol (h++t)
 obtain ⟨rest,eq⟩:=klineNormalize_dropLast_prefix pol h t
 have ze:full=pre++rest:=eq.symm
 obtain ⟨extra,sc,late⟩:=suffixScan pre rest
 obtain ⟨tail,mid⟩:(pre.dropLast <+: full):=(List.dropLast_prefix pre).trans ⟨rest,eq⟩
 have all:=actualGood oldPenRule pre
 refine ⟨tail,extra,mid.symm,(by change scanLocalFractals full=_;rw [ze,sc]),?_,?_⟩
 · change stack oldPenRule full=walk oldPenRule full (stack oldPenRule pre) extra
   rw [ze];unfold stack walk at *;rw [sc,List.foldl_append,sameFold];rfl
 · intro b hb
   refine tableStep pol (h++t) pre.dropLast tail mid.symm _ ?_ b ?_ ?_
   · intro c hc m hm
     have found:=(all c hc m hm).1
     refine ⟨?_,?_⟩
     · change m.1∈scanLocalFractals full;rw [ze,sc];exact List.mem_append_left _ found
     · have le:=centerBound 0 pre m.1 found;simp at le;rw [List.length_dropLast];omega
   · change b∈scanLocalFractals full;rw [ze,sc];exact List.mem_append_right _ hb
   · rw [List.length_dropLast];exact late _ hb
#print axioms useRaw
end R2.Future
