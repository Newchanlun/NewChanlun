import SlotsH
import AnchorH
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.Head.Checked
namespace HBridge
open Phase
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
abbrev ss (u:List B) (j:Nat) := point u (5*j+2)
def prior (u:List B) (j:Nat):Option X:=if j=1 then none else some (fslot u (j-1))
def wave (u:List B) (h k:Nat) := span (fslot u) 1 h ++ span (ss u) (h+1) (k-h)
theorem passSlot {u} (q:Q u) {j} (hj:1≤j) (lim:5*(j+1)≤N u) (tail:List X) :
    repair u (prior u j) (fslot u j::fslot u (j+1)::tail)=
      (repair u (prior u (j+1)) (fslot u (j+1)::tail)).map (fslot u j::·) := by
  have d:35≤N u:=(Rail.complete _ q).1
  have va:valid u (5*j):=⟨by omega,by omega⟩
  have vb:valid u (5*(j+1)):=⟨by omega,lim⟩
  have nxt:prior u (j+1)=some (fslot u j):=by simp [prior,show j≠0 by omega]
  rw [nxt]
  by_cases e:j=1
  · subst j
    apply pass (p:=none) q (by simp) va vb (noPrepend q d) _ (by decide)
    intro i _ pref _ eb;exact Index.noHead10 i ⟨pref,eb⟩
  · have p:valid u (5*(j-1)):=⟨by omega,by omega⟩
    rw [prior,ite_eq_right e]
    apply pass (p:=some (5*(j-1))) q (by simpa using p) va vb rfl _ (by omega)
    intro i _ pref pp eb
    exact Index.tight (p:=5*(j-1)) (t:=5*j) (by omega) ⟨pref,pp _ rfl,by simpa only [Nat.mul_succ] using eb⟩
theorem carry {u} (q:Q u) (s n:Nat) (pos:1≤s) (bound:5*(s+n)≤N u) (tail:List X) :
    repair u (prior u s) (span (fslot u) s n++fslot u (s+n)::tail)=
    (repair u (prior u (s+n)) (fslot u (s+n)::tail)).map (span (fslot u) s n++·) := by
  induction n generalizing s with
  | zero=>simp [span]
  | succ n ih=>
    have eq:s+(n+1)=(s+1)+n:=by omega
    rw [spCons,List.cons_append,eq]
    have start (v:Nat) (t:List X):∃l,span (fslot u) (s+1) v++fslot u (s+1+v)::t=fslot u (s+1)::l:=by
      cases v with
      | zero=>exact ⟨t,rfl⟩
      | succ v=>rw [spCons,List.cons_append];exact ⟨_,rfl⟩
    obtain ⟨l,e⟩:=start n tail
    rw [e,passSlot q pos (by omega),←e,ih _ (by omega) (by omega)]
    cases repair u (prior u (s+1+n)) (fslot u (s+1+n)::tail) <;> rfl
theorem snocSpan {α} (f:Nat→α) {h} (hp:1≤h) : span f 1 h=span f 1 (h-1)++[f h] := by
  conv_lhs=>rw [show h=h-1+1 by omega,spAdd,show 1+(h-1)=h by omega]
  rfl
theorem carry1 {u} (q:Q u) {h} (pos:2≤h) (bound:5*h≤N u) (tail:List X) :
    repair u none (span (fslot u) 1 h++tail)=
      (repair u (some (fslot u (h-1))) (fslot u h::tail)).map (span (fslot u) 1 (h-1)++·) := by
  rw [snocSpan _ (by omega),List.append_assoc]
  have c:=carry q 1 (h-1) (by decide) (by omega) tail
  rw [show 1+(h-1)=h by omega] at c
  simpa only [List.cons_append,List.nil_append,prior,ite_true,ite_eq_right (show h≠1 by omega)] using c
theorem last {u} (q:Q u) {k} (hk:7≤k) (lo:5*k≤N u) (hi:N u<5*k+5) :
    repair u (some (fslot u (k-1))) [fslot u k]=
       if 5*k+2≤N u then some [ss u k] else none := by
  let i:=5*k-1
  have lt:i<N u:=by dsimp [i];omega
  have e:=RailPeer.lastRepair q i lt (by dsimp [i];omega) (by change N u < i+6;dsimp [i];omega)
  change penPivots.penRepair _ _ _ _ _=_ at e
  have p:valid u (5*(k-1)):=⟨by omega,by omega⟩
  have t:valid u (5*k):=⟨by omega,lo⟩
  unfold repair fslot;rw [get p,get t]
  have eq:i-5=5*(k-1)-1:=by dsimp [i];omega
  simp only [eq] at e
  by_cases hit:5*k+2≤N u
  · have ix:i+2<N u:=by dsimp [i];omega
    rw [dite_eq_left ix] at e
    rw [ite_eq_left hit,ss,get (show valid u (5*k+2) from ⟨by omega,hit⟩)]
    simpa only [show i+2=5*k+2-1 by dsimp [i];omega] using e
  · rw [dite_eq_right (show ¬i+2<(data u).length by change ¬i+2<N u;dsimp [i];omega)] at e
    rw [ite_eq_right hit];exact e
theorem waveLast {u} (q:Q u) {k} (hk:7≤k) (lo:5*k≤N u) (hi:N u<5*k+5) :
    repair u none (wave u k k)=if 5*k+2≤N u then some (wave u (k-1) k) else none := by
  unfold wave
  rw [Nat.sub_self,show span (ss u) (k+1) 0=[] by rfl,carry1 q (by omega) lo,last q hk lo hi]
  by_cases yes:5*k+2≤N u
  · rw [ite_eq_left yes,ite_eq_left yes,show k-(k-1)=1 by omega,show k-1+1=k by omega];rfl
  · rw [ite_eq_right yes,ite_eq_right yes];rfl
theorem waveMiddle {u} (q:Q u) {h k} (hh:2≤h) (hk:h<k) (room:5*k+2≤N u) :
    repair u none (wave u h k)=some (wave u (h-1) k) := by
  let t:=span (ss u) (h+2) (k-(h+1))
  have s:span (ss u) (h+1) (k-h)=ss u (h+1)::t:=by
    rw [show k-h=(k-(h+1))+1 by omega,spCons]
  have s':span (ss u) (h-1+1) (k-(h-1))=ss u h::ss u (h+1)::t:=by
    rw [show h-1+1=h by omega,show k-(h-1)=(k-h)+1 by omega,spCons,s]
  have r:=release q (p:=5*(h-1)) (a:=5*h) (by omega) (by omega) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ t
  have eq:5*(h+1)+2=5*h+7:=by omega
  unfold wave
  rw [s,s',carry1 q hh (by omega)]
  simp only [ss,eq,fslot] at *
  rw [r];rfl
theorem waveHead {u} (q:Q u) {k} (hk:7≤k) :
    repair u none (wave u 1 k)=some (point u 2::point u 7::span (ss u) 2 (k-1)) := by
  have d:35≤N u:=(Rail.complete _ q).1
  unfold wave
  rw [show k-1=(k-2)+1 by omega,spCons]
  change repair u none (point u 5::point u 12::_)=some _
  rw [repair,fullSlot];simp [slot,yesPrepend q d,spCons];rfl
#print axioms waveLast
#print axioms waveMiddle
end HBridge
