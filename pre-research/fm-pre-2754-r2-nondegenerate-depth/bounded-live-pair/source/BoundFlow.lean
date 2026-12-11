import BoundEvent
import BoundPath
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Order Chan.Defs.Path Chan.Defs.Limits
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws ChanLab.Tower
open R2.CanonDeep R2.StreamDepth R2.Nested R2.ND R2.Delayed R2.Whole R2.WholeDeep R2.LivePair
open R2.Directional R2.Interval R2.AllDepth
namespace R2.Bounded
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
structure System (d:Nat) where
 layer : Nat→Edges
 join0 : Joined (layer 0)
 sign0 : PriceSign (layer 0)
 cell : ∀ k, k<d → Link (layer k) (layer (k+1))
namespace System
variable {d:Nat} (A:System d)
def tape := prices (A.layer 0)
def lane (k:Nat) (hk:k<d):Lane := ⟨A.layer k,A.layer (k+1),A.cell k hk⟩
theorem geo (q:Nat) : Stage.bottom (closedTicks (prefixOf A.tape q))=st (A.layer 0) (q-2) 1 := by
 match q with
 | 0 => rfl
 | 1 => rfl
 | m+2 => exact baseGeo A.sign0 A.join0 m
theorem start (q:Nat) (hd:0<d) :
 run 0 (quoted A.tape q)=lineState (A.lane 0 hd) (q-2) 1 := by
 have sn (r:Nat) : quoted A.tape (r+1)=quoted A.tape r++[some (st (A.layer 0) (r+1-2) 1)] := by
   simp only [quoted,List.range_succ,List.map_append,List.map_cons,List.map_nil,A.geo]
 have small (r:Nat) (le:r≤2) : run 0 (quoted A.tape r)=lineState (A.lane 0 hd) 0 1 := by
   have no:push 0 (lineState (A.lane 0 hd) 0 1) (some (st (A.layer 0) 0 1))=lineState (A.lane 0 hd) 0 1 :=
     idle _ _ _ (lineCap (A.lane 0 hd) 1 0 0 (by decide))
   have first : run 0 (quoted A.tape 0)=lineState (A.lane 0 hd) 0 1 := by
     have e:quoted A.tape 0=[some (st (A.layer 0) 0 1)] := by simp [quoted,A.geo]
     rw [e];exact no
   interval_cases r
   · exact first
   · rw [sn,runSnoc,first];exact no
   · rw [sn,runSnoc,sn,runSnoc,first,no];exact no
 match q with
 | 0 => exact small 0 (by decide)
 | 1 => exact small 1 (by decide)
 | m+2 =>
   simp only [Nat.add_sub_cancel]
   induction m with
   | zero=>exact small 2 (by decide)
   | succ m ih=>
     rw [sn,runSnoc,ih]
     exact linePush 0 (A.lane 0 hd) m 1 (by decide)
theorem flow (q k:Nat) (hk:k<d) :
 run k (inputs A.tape q k)=lineState (A.lane k hk) (R2.AllDepth.count q k) (21^k) := by
 induction k with
 | zero=>exact A.start q hk
 | succ k ih=>
   change run (k+1) (run k (inputs A.tape q k)).next=_
   rw [ih (by omega)]
   change run (k+1) (events (A.lane (k+1) hk).w (R2.AllDepth.count q (k+1)) (21*21^k))=_
   rw [lineRun _ _ _ _ (by positivity),pow_succ,Nat.mul_comm (21^k) 21]
theorem incoming (q k:Nat) (hk:k<d) :
 inputs A.tape q (k+1)=events (A.layer (k+1)) (R2.AllDepth.count q (k+1)) (21^(k+1)) := by
 rw [inputs,A.flow q k hk]
 simp only [lineState,lane,R2.AllDepth.count,pow_succ,Nat.mul_comm (21^k) 21]
theorem actual (q k:Nat) (hk:k<d) :
 readHistory (prefixOf A.tape q) k=R2.LivePair.ids (R2.AllDepth.count q (k+1)) :=
 (finiteBook ..).trans (congrArg R2.AllDepth.State.saved (A.flow q k hk))
theorem latestInput (q k:Nat) (hk:k≤d) :
 current A.tape q k = if k=0 ∨ 0<R2.AllDepth.count q k then some (st (A.layer k) (R2.AllDepth.count q k) (21^k)) else none := by
 cases k with
 | zero=>change ((quoted A.tape q).getLast?).join=_
         simp [quoted,List.range_succ,A.geo,R2.AllDepth.count]
 | succ k=>unfold current;rw [A.incoming q k (by omega)]
           cases e:R2.AllDepth.count q (k+1) with
           | zero=>simp [events,vlist]
           | succ m=>rw [eventsSnoc];simp
theorem rereads (q k i:Nat) (hk:k<d) (pub:i<(readHistory (prefixOf A.tape q) k).length) :
 let s:=st (A.layer k) (R2.AllDepth.count q k) (21^k)
 current A.tape q k=some s ∧ OnBooks s k i ∧
 s.raw[21*i]?=some (21^k*(21*i)) ∧ s.raw[21*i+10]?=some (21^k*(21*i+10)) ∧ s.raw[21*i+21]?=some (21^k*(21*i+21)) ∧
 ∀ path ps,result k s=some (path,ps) → evens 0 (i+1) <+: path := by
 intro s
 rw [A.actual q k hk] at pub
 simp only [R2.LivePair.ids,vl_len,R2.AllDepth.count,quota] at pub
 have enough:21*(i+1)+10≤R2.AllDepth.count q k:=by omega
 have coord (j:Nat) (hj:j≤R2.AllDepth.count q k) : s.raw[j]?=some (21^k*j):=by
   change (R2.CanonDeep.marks (R2.AllDepth.count q k) (21^k))[j]?=_
   rw [List.getElem?_eq_getElem (by simp [R2.CanonDeep.marks];omega)]
   simp [R2.CanonDeep.marks,Nat.mul_comm]
 refine ⟨?_,lineReal (A.lane k hk) (21^k) k i _ (by positivity) enough,coord _ (by omega),coord _ (by omega),coord _ (by omega),?_⟩
 · rw [A.latestInput q k (by omega),ite_eq_left (Or.inr (by omega))]
 · intro path ps now
   exact onSuccessfulFuture (linePre (A.lane k hk) (21^k) enough) (lineLatest (A.lane k hk) (21^k) k i (by positivity)) now
theorem atWall (k i:Nat) (hk:k<d) :
 let q:=deadline (k+1) (i+1)
 let s:=st (A.layer k) (21*(i+1)+10) (21^k)
 current A.tape q k=some s ∧ publishAt s k ((R2.Whole.marks rule k s.items).length-3)=some (evens 0 (i+1)) ∧
 readHistory (prefixOf A.tape q) k=R2.LivePair.ids (i+1) := by
 intro q s
 have eql : R2.AllDepth.count q k=21*(i+1)+10:=exactCount k _ (by omega)
 refine ⟨?_,lineLatest (A.lane k hk) _ k i (by positivity),?_⟩
 · rw [A.latestInput q k (by omega),eql,ite_eq_left (Or.inr (by omega))]
 · rw [A.actual q k hk,exactCount (k+1) (i+1) (by omega)]
theorem first (q k i:Nat) (hk:k<d) :
 i<(readHistory (prefixOf A.tape q) k).length ↔ deadline (k+1) (i+1)≤q := by
 rw [A.actual q k hk];simp only [R2.LivePair.ids,vl_len];exact threshold _ _ _ (by omega)
theorem full (q k n:Nat) (hk:k<d) (hn:0<n) (eq:R2.AllDepth.count q k=21*n) :
 ∃s, current A.tape q k=some s ∧ SignedRow k n s ∧ s.items.length=21*n := by
 refine ⟨st (A.layer k) (21*n) (21^k),?_,lineSigned (A.lane k hk) n _ k (by positivity) hn,by simp [st,items]⟩
 rw [A.latestInput q k (by omega),eq,ite_eq_left (Or.inr (by omega))]
end System
end R2.Bounded
