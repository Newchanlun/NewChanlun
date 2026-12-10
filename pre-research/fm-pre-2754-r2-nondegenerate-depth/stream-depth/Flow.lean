import Track
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Limits
open Chan.Proofs.InterfaceLaws Chan.Proofs.CanonicalTower ChanLab.Tower
open R2.CanonDeep
namespace R2.StreamDepth
/-- k 从第零行起；一份深度 k 完成母边需要这许多原始逐笔段。 -/
def width (k:Nat):Nat := 9^(k+1)
theorem wholeGo (w:Nat→E) {n h:Nat} (hn:0<n) (hh:0<h) (hw:Strict w n) (k f:Nat) :
 confirmedCutsGo rule .firstSegment k (st (fine w) (9*n) h) (f+1)=
    marks n (9*h)::confirmedCutsGo rule .firstSegment (k+1) (st w n (9*h)) f := by
 let s:=st (fine w) (9*n) h
 have ac:0::confirmedRow rule k s.items=marks n 9:=emittedRow w hh hw k
 have asc:=ascendRow w hn hh hw
 have he:=(ascend_info _ _ _ _ asc).2
 change marks n (9*h) = (marks n 9).map (fun v=>s.raw[v]?.getD 0) at he
 cases hz:confirmedRow rule k s.items with
 | nil=>rw [hz] at ac; have hl:=congrArg List.length ac; simp only [List.length_cons,List.length_nil,marks,vl_len] at hl;omega
 | cons j t=>
   change confirmedCutsGo rule .firstSegment k s (f+1)=_
   rw [hz] at ac
   rw [confirmedCutsGo,hz];dsimp only;rw [ac,←he]
   have asc' : s.ascend .firstSegment _ = some (_,_) := asc
   rw [asc']

theorem exactGo (k n h s fuel:Nat) (hn:0<n) (hh:0<h) (hf:k<fuel) :
    (confirmedCutsGo rule .firstSegment s (st (wave (k+1)) (width k*n) h) fuel)[k]?=
      some (marks n (width k*h)) := by
 induction k generalizing h s fuel with
 | zero=>
   cases fuel with
   | zero=>omega
   | succ f=>change (confirmedCutsGo rule .firstSegment s (st (fine (wave 0)) (9*n) h) (f+1))[0]?=_; rw [wholeGo _ hn hh (waveStrict 0 n)];rfl
 | succ k ih=>
   cases fuel with
   | zero=>omega
   | succ f=>
     have ew:width (k+1)=9*width k:=by simp [width,pow_succ _ (k+1),Nat.mul_comm]
     rw [ew,Nat.mul_assoc 9 (width k) n,Nat.mul_assoc 9 (width k) h]
     change (confirmedCutsGo rule .firstSegment s (st (fine (wave (k+1))) (9*(width k*n)) h) (f+1))[k+1]?=_
     have hw:0<width k*n:=Nat.mul_pos (by unfold width; positivity) hn
     rw [wholeGo _ hw hh (waveStrict _ _),List.getElem?_cons_succ,ih (9*h) (s+1) f (by omega) (by omega)]
     congr 2;ring
def clock (k N:Nat) := width k*N+2
def pathAt (k:Nat) := prices (wave (k+1))
def baseAt (k n:Nat) := closedTicks (prefixOf (pathAt k) n)
theorem base_milestone (k N:Nat) : (baseAt k (clock k N)).items=items (wave (k+1)) (width k*N) 1 :=
 ticks_path _ (waveStrict _) (waveSeam _) _
theorem bottom_milestone (k N:Nat) :
 Stage.bottom (baseAt k (clock k N))=st (wave (k+1)) (width k*N) 1 := by
 unfold Stage.bottom st;congr 1;rw [base_milestone];apply List.ext_getElem (by simp [marks,items,base_milestone]);intro i _ _;simp [marks]
theorem confirmedMilestone (k N:Nat) (hn:0<N) :
  (confirmedCuts rule .firstSegment (baseAt k (clock k N)))[k]?=some (marks N (width k)) := by
 rw [confirmedCuts,bottom_milestone,base_milestone]
 have hb:∀ j,j < width j := by
   intro j;induction j with
   | zero=>decide
   | succ j ih=>have hh:width (j+1)=9*width j:=by simp [width,pow_succ _ (j+1),Nat.mul_comm]
                rw [hh];omega
 have hb' := Nat.le_mul_of_pos_right (width k) hn
 simp only [items,vl_len]
 simpa using exactGo k N 1 0 (width k*N) hn (by decide) (by have:=hb k;omega)

theorem actualStages (k N h:Nat) (hn:0<N) (hh:0<h) :
 Through k (st (wave (k+1)) (width k*N) h) (st (wave 1) (9*N) (9^k*h)) := by
 induction k generalizing h with
 | zero=>simp [width];exact Through.zero _
 | succ k ih=>
   have ew:width (k+1)=9*width k:=by simp [width,pow_succ _ (k+1),Nat.mul_comm]
   rw [ew,Nat.mul_assoc]
   have hw:0<width k*N:=Nat.mul_pos (by unfold width; positivity) hn
   have eq:=Through.succ (step _ hw hh (waveStrict (k+1) _)) (ih (9*h) (by omega))
   simpa only [wave,pow_succ _ k,Nat.mul_assoc] using eq
#print axioms confirmedMilestone
#print axioms actualStages
end R2.StreamDepth
