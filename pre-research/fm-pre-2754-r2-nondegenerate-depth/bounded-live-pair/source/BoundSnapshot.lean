import Bound92
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Order Chan.Defs.Path Chan.Defs.Limits
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws ChanLab.Tower
open R2.CanonDeep R2.StreamDepth R2.Nested R2.ND R2.Delayed R2.Whole R2.WholeDeep R2.LivePair
open R2.Directional R2.Interval R2.AllDepth
namespace R2.Bounded
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
theorem lineRise (t:Lane) (k n h:Nat) (hn:0<n) (hh:0<h):
 rise k (st t.w (21*n) h)=some (st t.u n (21*h)) :=by
 let s:=st t.w (21*n) h
 obtain ⟨_,ps,_,actual,coords,_⟩:=(lineSigned t n h k hh hn).ledger
 apply riseFrom s _ k _ _ _ _ ps actual coords _ (lineAscend t k (21*n) (le_refl _) hn hh)
 apply List.ext_getElem (by simp [R2.CanonDeep.marks])
 intro i hi _
 simp only [List.length_map,R2.CanonDeep.marks,vl_len] at hi
 have fit:i*21<(R2.CanonDeep.marks (21*n) h).length:=by simp [R2.CanonDeep.marks];omega
 simp only [List.getElem_map,R2.CanonDeep.marks,vl_get]
 change ((R2.CanonDeep.marks (21*n) h)[i*21]?).getD 0=i*(21*h)
 rw [List.getElem?_eq_getElem fit];simp only [Option.getD_some,R2.CanonDeep.marks,vl_get]
 ring
namespace Case92
theorem alignedSnapshot (n:Nat) (hn:0<n) :
 let q:=441*n+2
 let s:=Stage.bottom (closedTicks (prefixOf two.tape q))
 SignedRow 0 (21*n) s ∧
 rise 0 s=some (st upper (21*n) 21) ∧
 SignedRow 1 n (st upper (21*n) 21) ∧
 stageAt s 2=some (st sky n 441) ∧ (readHistory (prefixOf two.tape q) 1).length=n-1 := by
 intro q s
 have eq:s=line (two.lane 0 (by decide)) (21*(21*n)) 1 := by
   rw [show s=st (two.layer 0) (q-2) 1 from two.geo q]
   have num:q-2=21*(21*n):=by dsimp [q];omega
   rw [num];rfl
 have one:rise 0 s=some (st upper (21*n) 21):=by
   rw [eq];exact lineRise (two.lane 0 (by decide)) 0 (21*n) 1 (by omega) (by decide)
 have next:rise 1 (st upper (21*n) 21)=some (st sky n 441) :=
   lineRise (two.lane 1 (by decide)) 1 n 21 hn (by decide)
 refine ⟨eq ▸ lineSigned (two.lane 0 (by decide)) (21*n) 1 0 (by decide) (by omega),one,
   lineSigned (two.lane 1 (by decide)) n 21 1 (by decide) hn,?_,?_⟩
 · have eq1:stageAt s 1=some (st upper (21*n) 21):=one
   rw [stageAt,eq1];exact next
 · rw [two.actual q 1 (by decide)];simp only [R2.LivePair.ids,vl_len,R2.AllDepth.count,quota,q];omega
#print axioms alignedSnapshot
end Case92
end R2.Bounded
