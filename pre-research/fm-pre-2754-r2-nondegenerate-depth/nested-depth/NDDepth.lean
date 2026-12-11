import NDRise
import NDMarket
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Limits Chan.Proofs.CanonicalTower
open R2.CanonDeep R2.Nested R2.Directional R2.WholeDeep R2.StreamDepth
namespace R2.ND
def clock (d:Nat):=21^d+2
def tape (q:Nat):Stage ℚ:=Stage.bottom (closedTicks (prefixOf theTick q))
def stageAt (s:Stage ℚ):Nat→Option (Stage ℚ)
| 0=>some s
| k+1=>(stageAt s k).bind (rise k)
def geo (d k:Nat):=st (spine k) (21^(d-k)) (21^k)
theorem realBase (d:Nat):tape (clock d)=geo d 0:=by
 have hx:=(ticks_path (spine 0) (strict21 0) (seam21_ 0) (21^d))
 rw [←sameMarket] at hx
 unfold tape clock geo Stage.bottom st;simp only [Nat.sub_zero,pow_zero];congr 1
 rw [hx];apply List.ext_getElem (by simp [marks,items]);intro i _ _;simp [marks]
theorem rowAt (d k:Nat) (hk:k<d):
 let n:=21^(d-(k+1))
 SignedRow k n (geo d k) ∧
 (geo d k).ascend .firstSegment (marks n (21^(k+1)))=some (marks n 21,geo d (k+1)) ∧
 rise k (geo d k)=some (geo d (k+1)):=by
 intro n
 have eq:21^(d-k)=21*n:=by
   dsimp [n];rw [show d-k=(d-(k+1))+1 by omega,pow_succ,Nat.mul_comm]
 have h:21^(k+1)=21*21^k:=by rw [pow_succ,Nat.mul_comm]
 have nn:0<n:=by dsimp [n];positivity
 have hh:0<21^k:=by positivity
 simpa only [geo,eq,h] using And.intro (signedRow k n (21^k) k hh nn)
   (And.intro (ascend21 k k nn hh) (rise21 k k n _ nn hh))
theorem stageExact (d k:Nat) (hk:k≤d):stageAt (tape (clock d)) k=some (geo d k):=by
 induction k with
 | zero=>exact congrArg some (realBase d)
 | succ k ih=>
   rw [stageAt,ih (by omega)];exact (rowAt d k (by omega)).2.2
theorem topExact (d:Nat):
 geo d d=⟨[seg (100,100+amplitude d) 0 (21^d)],[0,21^d]⟩:=by
 unfold geo st items marks;simp only [Nat.sub_self,pow_zero]
 change Stage.mk [seg (spine d 0) 0 (21^d)] [0*(21^d),1*(21^d)]=_;simp [origin21]
theorem marketPositive : ∀i, 100≤theTick i:=by
 have pair (t i:Nat):100≤(spine t i).1 ∧ 100≤(spine t i).2:=by
   induction i using Nat.strong_induction_on generalizing t with
   | ind i ih=>
     by_cases z:i=0
     · subst i;rw [origin21];simp [amplitude];positivity
     · rw [spine];simp only [z,↓reduceDIte]
       let e:=spine (t+1) (i/21)
       have lb:100≤e.1 ∧ 100≤e.2:=ih _ (Nat.div_lt_self (by omega) (by decide)) _
       have range (r:Nat) (hr:r≤21):0≤v r ∧ v r≤62:=by interval_cases r <;> decide +kernel
       have lower (x:ℚ) (l:0≤x) (u:x≤62):100≤cv e x:=by
         have a:=mul_nonneg (sub_nonneg.mpr lb.1) (sub_nonneg.mpr u)
         have b:=mul_nonneg (sub_nonneg.mpr lb.2) l
         unfold cv;nlinarith
       exact ⟨lower _ (range _ (by omega)).1 (range _ (by omega)).2,lower _ (range _ (by omega)).1 (range _ (by omega)).2⟩
 intro i;rw [sameMarket];exact (pair 0 i).1

/-- 固定一条逐笔正价史；每个有限深度在自己的实际时钟上完成两子归并。
每一行将取账、净向、确认界、原账拼接、全局最远分解及下一次真实升层绑定在同一 stage 上。 -/
theorem allNestedSameTicks :
 (∀i,100≤theTick i) ∧ ∀ d,
   stageAt (tape (clock d)) d=some ⟨[seg (100,100+amplitude d) 0 (21^d)],[0,21^d]⟩ ∧
   ∀ k,k<d →
    let n:=21^(d-(k+1))
    stageAt (tape (clock d)) k=some (geo d k) ∧
    SignedRow k n (geo d k) ∧
    (geo d k).ascend .firstSegment (marks n (21^(k+1)))=some (marks n 21,geo d (k+1)) ∧
    rise k (geo d k)=some (geo d (k+1)) :=
 ⟨marketPositive, fun d=>⟨(stageExact d d le_rfl).trans (congrArg some (topExact d)),
     fun k hk=>⟨stageExact d k (by omega),rowAt d k hk⟩⟩⟩
#print axioms allNestedSameTicks
end R2.ND
