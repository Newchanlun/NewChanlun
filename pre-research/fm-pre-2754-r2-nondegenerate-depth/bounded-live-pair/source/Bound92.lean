import BoundFlow
import Bound92Geom
import Frozen443
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Order Chan.Defs.Path Chan.Defs.Limits
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws ChanLab.Tower
open R2.CanonDeep R2.StreamDepth R2.Nested R2.ND R2.Delayed R2.Whole R2.WholeDeep R2.LivePair
open R2.Directional R2.Interval R2.AllDepth
namespace R2.Bounded
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
namespace Case92
def levels : Nat→Edges | 0=>lower | 1=>upper | _+2=>sky
def two : System 2 := {
 layer:=levels
 sign0:=signOfLink lowerLink
 join0:=joinOfLink lowerLink (joinOfLink topLink skyJoin)
 cell:=by intro k hk;interval_cases k
          · exact lowerLink
          · exact topLink }
theorem sameQuote : two.tape=quote := rfl
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem original443 : prefixOf two.tape 443=R2.FinitePair.Case92.history := by decide +kernel
theorem deck101 (i:Nat):∃ j:Fin 101,two.tape i=100+(j.val:ℚ) := by
 obtain ⟨j,e⟩:=onGrid i
 exact ⟨⟨j.val,by have := j.isLt;omega⟩,e⟩
theorem period882 (i:Nat) : two.tape (i+882)=two.tape i := congrArg Prod.fst (lowerCycle i)
theorem firstTwo (q i:Nat) :
 (i<(readHistory (prefixOf two.tape q) 0).length ↔ 21*(i+1)+12≤q) ∧
 (i<(readHistory (prefixOf two.tape q) 1).length ↔ 441*(i+1)+222≤q) := by
 rw [two.first q 0 i (by decide),two.first q 1 i (by decide)]
 simp only [deadline]; constructor <;> constructor <;> omega
theorem closedAt (n:Nat) (hn:0<n) :
 let q:=441*n+222
 let s:=st upper (21*n+10) 21
 current two.tape q 1 = some s ∧
 publishAt s 1 ((R2.Whole.marks rule 1 s.items).length-3)=some (evens 0 n) ∧
 readHistory (prefixOf two.tape q) 1=R2.LivePair.ids n := by
 obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
 have eq:deadline 2 (i+1)=441*(i+1)+222:=by simp only [deadline];omega
 simpa only [eq,pow_one,show two.layer 1=upper from rfl] using two.atWall 1 i (by decide)
/-- 两行同时能以真双子铺满全部实收段；各自的最右快照块尚未发布。 -/
theorem simultaneous (n:Nat) (hn:0<n) :
 let q:=441*n+23
 (∃a,current two.tape q 0=some a ∧ SignedRow 0 (21*n+1) a ∧ a.items.length=21*(21*n+1)) ∧
 (∃b,current two.tape q 1=some b ∧ SignedRow 1 n b ∧ b.items.length=21*n) ∧
 (readHistory (prefixOf two.tape q) 1).length=n-1 := by
 intro q
 have c:R2.AllDepth.count q 0=21*(21*n+1):=by dsimp [q,R2.AllDepth.count];omega
 have u:R2.AllDepth.count q 1=21*n:=by dsimp [q,R2.AllDepth.count,quota];omega
 refine ⟨two.full q 0 (21*n+1) (by decide) (by omega) c,two.full q 1 n (by decide) hn u,?_⟩
 rw [two.actual q 1 (by decide)]
 simp only [R2.LivePair.ids,vl_len]
 change quota (R2.AllDepth.count q 1)=n-1
 rw [u];dsimp [quota];omega
#print axioms simultaneous
#print axioms closedAt
#print axioms original443
end Case92
end R2.Bounded
