import Bridge
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower
open ChanLab.Tower R2.CanonDeep R2.RowZero R2.RowOne
namespace R2.IncTower
variable {P:Type} [LinearOrder P]
/-- 深度上限在读行情前选定；结论覆盖限内每一行，不读后缀。 -/
theorem finiteRows (d:Nat) (K:Option Nat) (k n fuel:Nat) (xs:List (Token P))
 (g:Good n (stage xs)) (lic:Licensing K (shapes xs)) (hf:xs.length≤fuel) (index:Nat) (hd:index<d):
 line (runCells K d xs) index=(confirmedCutsGo rule .firstSegment k (stage xs) fuel)[index]? := by
 induction d generalizing K k fuel xs index with
 | zero=>omega
 | succ d ih=>
   rw [splitRun]
   have b:=bridge K k n xs g lic
   cases h:confirmedRow rule k (shapes xs) with
   | nil=>
     rw [h] at b
     obtain ⟨out,cl⟩:=b
     have stop:confirmedCutsGo rule .firstSegment k (stage xs) fuel=[]:=by
       cases fuel with | zero=>rfl | succ f=>simp [confirmedCutsGo,stage,h]
     rw [stop,out];cases index with
     | zero=>simpa [line] using cl
     | succ i=>exact lineInit d i
   | cons j js=>
     rw [h] at b
     obtain ⟨_,cl,up,next,small⟩:=b
     cases fuel with
     | zero=>omega
     | succ f=>
       have unfoldStep:confirmedCutsGo rule .firstSegment k (stage xs) (f+1)=
           proj (raw xs) (0::j::js)::confirmedCutsGo rule .firstSegment (k+1) (stage (transcript K xs).2) f:=by
         rw [confirmedCutsGo]
         change (match confirmedRow rule k (shapes xs) with | []=>_ | _::_=>_) = _
         rw [h];change (match (stage xs).ascend .firstSegment (proj (raw xs) (0::j::js)) with
                 | some (_,u)=>_::confirmedCutsGo rule _ _ u f | none=>[])=_
         rw [up];rfl
       rw [unfoldStep]
       cases index with
       | zero=>simpa [line] using cl
       | succ i=>
         exact ih none (k+1) f (transcript K xs).2 next (by intro L h;contradiction) (by omega) i (by omega)
#print axioms finiteRows
end R2.IncTower
