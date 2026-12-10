import Tick
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level Chan.Defs.Order Chan.Defs.Limits
open R2.CanonDeep
namespace R2.StreamDepth
set_option linter.unusedSimpArgs false
def mother (i:Nat) : E := if i%2=0 then (0,10) else (10,0)
def wave : Nat→Nat→E | 0=>mother | d+1=>fine (wave d)
theorem waveStrict (d n:Nat) : Strict (wave d) n := by
 induction d generalizing n with
 | zero=>intro i _;unfold wave mother;split <;> decide
 | succ d ih=>intro i hi;exact strictFine (ih n) i (by omega)
theorem waveSeam (d n:Nat) : Seam (wave d) n := by
 induction d generalizing n with
 | zero=>
   intro i _
   by_cases h:i%2=0
   · have h':(i+1)%2≠0:=by omega
     simp [wave,mother,h,h',orient]
   · have h':(i+1)%2=0:=by omega
     simp [wave,mother,h,h',orient]
 | succ d ih=>intro i hi;exact seamFine (waveStrict d n) (ih n) i (by omega)
def prices (w:Nat→E) : InfPath ℚ := fun i=>(w i).1
def rawObs (w:Nat→E) (i:Nat) : Obs := ((seg (w i) i 1).range,(seg (w i) i 1).source)
def obsAt (w:Nat→E) (i:Nat) := point (prices w i) i
theorem vl_end {α:Type} (n:Nat) (f:Nat→α) : vlist (n+1) f=vlist n f++[f n] := by
 unfold vlist;rw [List.ofFn_succ',List.concat_eq_append];rfl
theorem obs_pref (w:Nat→E) (i n:Nat) :
 obsFrom i (vlist n (fun j=>prices w (i+j)))=vlist n (fun j=>obsAt w (i+j)) := by
 induction n generalizing i with
 | zero=>rfl
 | succ n ih=>
   rw [vl_succ,vl_succ (f:=fun j=>obsAt w (i+j))]
   simpa [obsFrom,obsAt,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using congrArg (List.cons (obsAt w i)) (ih (i+1))
theorem atCmp (w:Nat→E) (i:Nat) (hn:(w i).1≠(w i).2) (he:(w i).2=(w (i+1)).1) :
 rangeStep (obsAt w i).1 (obsAt w (i+1)).1=some (orient (w i)) := by
 rcases lt_or_gt_of_ne hn with h|h
 · simp [obsAt,prices,point,rangeStep,Bar.strictUp,Bar.strictDown,orient,←he,h]
 · simp [obsAt,prices,point,rangeStep,Bar.strictUp,Bar.strictDown,orient,←he,h,not_lt.mpr h.le]
theorem atJoin (w:Nat→E) (i:Nat) (he:(w i).2=(w (i+1)).1) :
 mergeO (obsAt w i) (obsAt w (i+1))=rawObs w i := by
 simp [mergeO,obsAt,prices,point,rawObs,seg,hullInterval,Span.join,←he,
       Nat.min_eq_left (by omega : i≤i+1),Nat.max_eq_right (by omega : i≤i+1)]
theorem scanPath (w:Nat→E) (hw:∀ n,Strict w n) (hs:∀ n,Seam w n) (n:Nat) :
  (vlist (n+1) (fun j=>obsAt w (j+1))).foldl advance (initial (obsAt w 0)) =
  ⟨obsAt w (n+1),rawObs w n,some (orient (w 0)),some (orient (w n)),(vlist n (rawObs w)).reverse⟩ := by
 induction n with
 | zero=>
   have cmp:=atCmp w 0 (hw 1 0 (by decide)) (hs 2 0 (by decide)).1
   change advance (initial _) (obsAt w 1)=_
   simp [advance,initial,cmp,atJoin w 0 (hs 2 0 (by decide)).1,vlist]
 | succ n ih=>
   rw [vl_end (n+1),List.foldl_append,ih]
   have cmp:=atCmp w (n+1) (hw (n+2) _ (by omega)) (hs (n+3) (n+1) (by omega)).1
   have dif:orient (w n)≠orient (w (n+1)):=(hs (n+2) n (by omega)).2
   simp [advance,cmp,dif,atJoin w (n+1) (hs (n+3) (n+1) (by omega)).1,vl_end n]
theorem emittedSeg (w:Nat→E) (i:Nat) :
 (if orient (w i) = .up then (rawObs w i).1.lo else (rawObs w i).1.hi)=(w i).1 ∧
 (if orient (w i) = .up then (rawObs w i).1.hi else (rawObs w i).1.lo)=(w i).2 := by
 by_cases h:(w i).1<(w i).2
 · simp [orient,rawObs,seg,h,min_eq_left h.le,max_eq_right h.le]
 · simp [orient,rawObs,seg,h,min_eq_right (le_of_not_gt h),max_eq_left (le_of_not_gt h)]
theorem altPath (w:Nat→E) (hs:∀ n,Seam w n) (j n:Nat) :
 (alternateRanges (orient (w j)) (vlist n fun r=>rawObs w (j+r))).val.items =
 vlist n (fun r=>seg (w (j+r)) (j+r) 1) := by
 induction n generalizing j with
 | zero=>rfl
 | succ n ih=>
   rw [vl_succ,vl_succ (f:=fun r =>seg (w (j+r)) (j+r) 1)]
   simp only [Nat.add_zero,alternateRanges]
   have hf : (orient (w j)).flip=orient (w (j+1)) := by
     have hd:=(hs (j+2) j (by omega)).2
     cases h:orient (w j) <;> cases h':orient (w (j+1)) <;> simp_all [Dir.flip]
   rw [hf]
   congr 1
   · have h:=emittedSeg w j
     cases he:w j with
     | mk a b=>
       by_cases h:a<b
       · simp [rawObs,he,seg,orient,h,min_eq_left h.le,max_eq_right h.le]
       · simp [rawObs,he,seg,orient,h,min_eq_right (le_of_not_gt h),max_eq_left (le_of_not_gt h)]
   · simpa only [Nat.add_assoc,Nat.add_comm 1] using ih (j+1)
theorem ticks_path (w:Nat→E) (hw:∀ n,Strict w n) (hs:∀ n,Seam w n) (m:Nat) :
 (closedTicks (prefixOf (prices w) (m+2))).items=items w m 1 := by
 have obs := obs_pref w 0 (m+2)
 simp only [Nat.zero_add] at obs
 change (closedObs (obsFrom 0 (vlist (m+2) (prices w)))).items = _
 rw [obs,vl_succ,closedObs,scanPath w hw hs]
 simpa [items] using altPath w hs 0 m
#print axioms ticks_path
end R2.StreamDepth
