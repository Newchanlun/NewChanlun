import Case
import Chan.Proofs.RealEndpoints
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level Chan.Proofs.RealEndpoints
open Chan.Proofs.BaseInstanceBasics ChanLab.Tower R2.CanonDeep R2.StreamDepth
namespace R2.RowOne
theorem sealedJoin (h:List ℚ):HasJoinedEndpoints (closedTicks h) := by
 let full:=(tickBase.build (timeTicks h)).seq
 have he:(closedTicks h).items=full.items.dropLast:=tick_actual h
 have good:= (tickBase_strictPriceDir_zigzag_joined_spans (timeTicks h)).2.2.1
 intro p hp;apply good p
 have pref:(closedTicks h).items<+:full.items:=by rw [he];exact List.dropLast_prefix _
 obtain ⟨t,e⟩:=pref
 rw [←e];exact (R2.RowZero.paired_prefix _ _).subset hp
/-- 正式粗化保留真实出口/入口；包络定向的 zigEnd/zigStart 是另一件事。 -/
theorem coarseJoin (h:List ℚ) {i j k:Nat} {a b:Seg ℚ}
 (ha:BlockRule.coarsen (closedTicks h).items i j .firstSegment=some a)
 (hb:BlockRule.coarsen (closedTicks h).items j k .firstSegment=some b):
 a.exit=b.entry := by
 obtain ⟨_,hbnd,ij,_,_,aEnd,_⟩:=coarsen_first_endpoints ha
 obtain ⟨jb,_,_,_,bStart,_,_⟩:=coarsen_first_endpoints hb
 rw [aEnd,bStart]
 let xs:=(closedTicks h).items
 have adjacent (t:Nat) (len:t+1<xs.length):xs[t].exit=xs[t+1].entry:=by
   have zl:t<(xs.zip xs.tail).length:=by simp;omega
   have yes:=(sealedJoin h) _ (List.getElem_mem (l:=xs.zip xs.tail) zl)
   simpa [List.getElem_zip,List.getElem_tail] using yes
 exact (show xs[j-1].exit=xs[j].entry by
   have ej:j-1+1=j:=by omega
   have v:=adjacent (j-1) (by simpa [ej] using jb)
   simpa [ej] using v)
#print axioms coarseJoin
end R2.RowOne
