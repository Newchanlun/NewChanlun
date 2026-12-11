import Bound92
import Mathlib.Data.Finset.Card
import BoundFamily
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Order Chan.Defs.Path Chan.Defs.Limits
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws ChanLab.Tower
open R2.CanonDeep R2.StreamDepth R2.Nested R2.ND R2.Delayed R2.Whole R2.WholeDeep R2.LivePair
open R2.Directional R2.Interval R2.AllDepth
namespace R2.Bounded
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
namespace System
variable {d:Nat} (A:System d)
theorem identify {q k:Nat} (hk:k≤d) {s:S} (e:current A.tape q k=some s) :
 s=st (A.layer k) (R2.AllDepth.count q k) (21^k) := by
 rw [A.latestInput q k hk] at e;split at e
 · exact (Option.some.inj e).symm
 · contradiction
theorem health {q k:Nat} (hk:k<d) {s:S} (e:current A.tape q k=some s) :
 (result k s).isSome=true := by
 have eq:result k s=result 0 s:=by unfold result;rw [levelCoords k]
 rw [eq,A.identify (by omega) e];exact lineHealthy (A.lane k hk) _ _ (by positivity)
theorem recalc (q k:Nat) (hk:k<d) :
 (current A.tape q k).bind (fun s=>liftPrefix s (readHistory (prefixOf A.tape q) k))=
 current A.tape q (k+1) := by
 rw [A.actual q k hk,A.latestInput q (k+1) (by omega)]
 by_cases z:R2.AllDepth.count q (k+1)=0
 · simp only [z,Nat.not_lt_zero,Nat.succ_ne_zero,false_or,ite_false]
   cases current A.tape q k with
   | none=>rfl
   | some s=>exact liftEmpty s
 · have pos:0<R2.AllDepth.count q (k+1):=Nat.pos_of_ne_zero z
   have fit:=stepCap q k
   rw [ite_eq_left (Or.inr pos),A.latestInput q k (by omega),ite_eq_left (Or.inr (by omega)),Option.bind_some]
   simpa only [lane,pow_succ,Nat.mul_comm (21^k) 21] using
    lineLift (A.lane k hk) (R2.AllDepth.count q k) (R2.AllDepth.count q (k+1)) (21^k) fit pos (by positivity)
theorem firstProposal (q k i:Nat) (hk:k<d) :
 (∃r≤q, ∃s z p, current A.tape r k=some s ∧ publishAt s k z=some p ∧ 2*(i+1)∈p)
 ↔ deadline (k+1) (i+1)≤q := by
 constructor
 · rintro ⟨r,le,s,z,p,cur,off,mem⟩
   rw [A.identify (by omega) cur] at off
   have enough:=lineMin (l:=A.lane k hk) (by positivity : 0<21^k) off mem
   exact ((threshold k (21*(i+1)+10) r (by omega)).1 enough).trans le
 · intro le;obtain ⟨cur,pub,_⟩:=A.atWall k i hk;exact ⟨_,le,_,_,_,cur,pub,lastEven i⟩
end System
/-- 固定路径后，逐层、逐块、逐前缀均使用原有限报价入口和当拍实际账本。 -/
def Forever (x:Nat→ℚ) (d:Nat) := ∀k,k<d → ∀q i,
 (i<(readHistory (prefixOf x q) k).length ↔ deadline (k+1) (i+1)≤q) ∧
 (i<(readHistory (prefixOf x q) k).length → ∃s,current x q k=some s ∧ OnBooks s k i)
theorem forever {d:Nat} (A:System d): Forever A.tape d := by
 intro k hk q i;refine ⟨A.first q k i hk,?_⟩
 intro e;obtain ⟨cur,books,_⟩:=A.rereads q k i hk e
 exact ⟨_,cur,books⟩
theorem fixed101 : ∃x:Nat→ℚ,(∀j,∃a:Fin 101,x j=100+(a.val:ℚ)) ∧
 (∀j,x (j+882)=x j) ∧ Forever x 2 :=
 ⟨Case92.two.tape,Case92.deck101,Case92.period882,forever Case92.two⟩
theorem anyFixedDepth (d:Nat) :
 ∃(G:Finset ℚ)(x:Nat→ℚ), G.card≤2*21^d ∧ (∀p∈G,100≤p ∧ p≤191) ∧
 (∀j,x j∈G) ∧ (∀j,x (j+2*21^d)=x j) ∧ Forever x d := by
 let W:=Wheel.family d
 refine ⟨W.priceset.toFinset,W.toSystem.tape,?_,?_,?_,?_,forever _⟩
 · apply (List.toFinset_card_le W.priceset).trans
   rw [Wheel.priceset,vl_len,Wheel.size]
 · intro p hp;obtain ⟨i,e⟩:=List.mem_ofFn.mp (List.mem_toFinset.mp hp : p∈W.priceset)
   rw [←e];exact W.band i.val
 · intro j;exact List.mem_toFinset.mpr (W.contains j)
 · intro j;rw [←Wheel.size d];exact congrArg Prod.fst (W.cycle j)
#print axioms fixed101
#print axioms anyFixedDepth
#print axioms System.recalc
#print axioms System.full
#print axioms System.firstProposal
#print axioms System.rereads
end R2.Bounded
