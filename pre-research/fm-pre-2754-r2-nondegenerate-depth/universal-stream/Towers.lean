import Spine
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Limits
open Chan.Proofs.InterfaceLaws Chan.Proofs.CanonicalTower ChanLab.Tower
open R2.CanonDeep R2.StreamDepth
namespace R2.UniversalStream
theorem width_next (k:Nat):width (k+1)=9*width k:=by simp [width,pow_succ _ (k+1),Nat.mul_comm]
theorem width_pos (k:Nat):0<width k:=by unfold width;positivity
theorem bottomAt (k N:Nat) : Stage.bottom (base (clock k N))=st (edge 0) (width k*N) 1 := by
 have he:(base (clock k N)).items=items (edge 0) (width k*N) 1:=units _
 unfold Stage.bottom st;congr 1;rw [he];apply List.ext_getElem (by simp [marks,items]);intro i _ _;simp [marks]
theorem entireRow (k h n step s fuel:Nat) (hn:0<n) (hh:0<step) (hf:k<fuel) :
    (confirmedCutsGo rule .firstSegment s (st (edge h) (width k*n) step) fuel)[k]?=
      some (marks n (width k*step)) := by
 induction k generalizing step h s fuel with
 | zero=>
   cases fuel with
   | zero=>omega
   | succ f=>rw [self h];change (confirmedCutsGo rule .firstSegment s (st (fine (edge (h+1))) (9*n) step) (f+1))[0]?=_
             rw [wholeGo _ hn hh (strict _ n)];rfl
 | succ k ih=>
   cases fuel with
   | zero=>omega
   | succ f=>
     rw [width_next,Nat.mul_assoc 9 (width k) n,Nat.mul_assoc 9 (width k) step,self h]
     have hw:0<width k*n:=Nat.mul_pos (width_pos _) hn
     rw [wholeGo _ hw hh (strict _ _),List.getElem?_cons_succ,ih (h+1) (9*step) (s+1) f (by omega) (by omega)]
     congr 2;ring
theorem confirmedAt (k N:Nat) (hn:0<N) :
  (confirmedCuts rule .firstSegment (base (clock k N)))[k]?=some (marks N (width k)) := by
 rw [confirmedCuts,bottomAt]
 have e:(base (clock k N)).items=items (edge 0) (width k*N) 1:=units _
 rw [e,items,vl_len]
 have hb:∀ j,j < width j := by
   intro j;induction j with | zero=>decide | succ j ih=>rw [width_next];omega
 have hb' := Nat.le_mul_of_pos_right (width k) hn
 simpa using entireRow k 0 N 1 0 (width k*N) hn (by decide) (by have:=hb k;omega)
theorem stages (k h N stepN:Nat) (hn:0<N) (hp:0<stepN) :
 Through k (st (edge h) (width k*N) stepN) (st (edge (h+k)) (9*N) (9^k*stepN)) := by
 induction k generalizing h stepN with
 | zero=>simp [width];exact Through.zero _
 | succ k ih=>
   rw [width_next,Nat.mul_assoc]
   have hw:0<width k*N:=Nat.mul_pos (width_pos _) hn
   have eq:=Through.succ (step _ hw hp (strict (h+1) _)) (ih (h+1) (9*stepN) (by omega))
   rw [show h+(k+1)=(h+1)+k by omega,pow_succ,Nat.mul_assoc]
   rwa [←self h] at eq
theorem labelsAt (k N:Nat) (hn:0<N) :
 Through k (Stage.bottom (base (clock k N))) (st (edge k) (9*N) (9^k)) ∧
 CertifiedAt (st (edge k) (9*N) (9^k)) (st (edge (k+1)) N (width k)) (marks N (width k)) (marks N 9) ∧
 ∀ j<N, ∃ b:Finished (st (edge k) (9*N) (9^k)).items,
   b.first=9*j ∧ b.stop=9*j+9 ∧
   (st (edge k) (9*N) (9^k)).raw[b.first]?=some (idAt k j).first ∧
   (st (edge k) (9*N) (9^k)).raw[b.stop]?=some (idAt k j).stop ∧
   classifyTrend b=some (if j%2=0 then .uptrend else .downtrend) := by
 constructor
 · rw [bottomAt];simpa using stages k 0 N 1 hn (by decide)
 have ew:width k=9*9^k:=by simp [width,pow_succ,Nat.mul_comm]
 constructor
 · have a:=fixedStep (edge (k+1)) (h:=9^k) hn (by positivity) (strict _ N)
   rwa [←self k,←ew] at a
 intro j hj
 have ce:=certifiedRow (edge (k+1)) (strict _ N) j hj (h:=9^k)
 rw [←self k] at ce
 obtain ⟨b,hb,ht,hc⟩:=ce
 refine ⟨b,hb,ht,?_,?_,hc.trans (congrArg some (alternatingKind _ _))⟩
 · rw [hb];change (marks (9*N) (9^k))[9*j]?=_
   rw [List.getElem?_eq_getElem (by simp [marks];omega)]
   simp only [marks,vl_get,idAt,ew,Option.some.injEq];ring
 · rw [ht];change (marks (9*N) (9^k))[9*j+9]?=_
   rw [List.getElem?_eq_getElem (by simp [marks];omega)]
   simp only [marks,vl_get,idAt,ew,Option.some.injEq];ring
#print axioms confirmedAt
#print axioms labelsAt
end R2.UniversalStream
