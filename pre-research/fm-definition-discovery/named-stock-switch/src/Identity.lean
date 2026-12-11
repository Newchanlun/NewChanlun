import Experiments
import Conservation
open Joint FundFills
namespace Switch
-- 在已入队、已到生效拍的异名许可内，何时能激活新证券（先以零股带现金开账）？
theorem retarget_iff (q : Nat) (p : Quotes) (v : Lane) (r : Permit)
    (has : v.pending=some r) (src : r.src=v.now.name) (ne : r.src≠r.dst) (old : r.seen<q) :
    (prepare q p v).now.name=r.dst ↔ v.now.job=.sellOld r ∧ canSweep v.now=true := by
  constructor
  · intro nm
    have dif : (prepare q p v).now.name≠v.now.name := by rw [nm,←src];exact ne.symm
    obtain ⟨a,ha,j,c,_⟩:=noRelabel q p v dif
    rw [has] at ha;cases Option.some.inj ha;exact ⟨j,c⟩
  · rintro ⟨j,c⟩
    have no : ¬(r.src≠v.now.name ∨ r.dst=r.src ∨ q≤r.seen) := by grind
    simp [prepare,has,no,j,c]

-- 已归档的逐单来源供审计；它不是再次行动时要扫描的证券仓位。
def trail (v : Lane) (archive : List Slice) : Lane := {v with past:=v.past++archive}
theorem carryTrail (q : Nat) (p : Quotes) (v : Lane) (a : List Slice) :
    prepare q p (trail v a)=trail (prepare q p v) a := by
  cases h:v.pending with
  | none=>simp [prepare,trail,h]
  | some r=>
    by_cases ok : r.src≠v.now.name ∨ r.dst=r.src ∨ q≤r.seen
    · simp [prepare,trail,h,ok]
    · cases j:v.now.job with
      | oldPair t=>cases rr:ready v.now <;> simp [prepare,trail,h,ok,j,rr]
      | buyNew r0=>cases rr:ready v.now <;> simp [prepare,trail,h,ok,j,rr]
      | sellOld r0=> by_cases same : r0=r <;> cases sw:canSweep v.now <;> simp [prepare,trail,h,ok,j,sw,same]
theorem stepTrail (q : Nat) (p : Quotes) (d : Liquidity) (x : Pair Lane) (f l : List Slice) :
    step q p d ⟨trail x.fast f,trail x.slow l⟩ =
    ⟨trail (step q p d x).fast f,trail (step q p d x).slow l⟩ := by
  simp only [step,carryTrail];rfl

-- 两张同为买单但证券不同。慢重保留1105的甲挂单，快重1107新买丁。
def split6 := step 1106 (prices 1106) (depths 0 1 0 0) (start 142 (some ad) 0)
def split7 := step 1107 (prices 1107) (depths 1 0 1 0) split6
theorem twoBuyingNames :
    split6.slow.now.name=.a ∧ split6.slow.now.submittedAt=1105 ∧
    split6.slow.now.state.live=some ⟨.buy,1,139⟩ ∧
    counts (prices 1107) (depths 1 0 1 0) (prepare 1107 (prices 1107) split6.fast)
      (prepare 1107 (prices 1107) split6.slow)=(1,1) ∧
    audit split7.fast=(.d,27,0,1,none) ∧ audit split7.slow=(.a,145,1,0,none) := by decide +kernel

-- 昨天未成的丁单：今天重新选甲、有新任务也不取消丁单，更不按甲价成交。
def priceMiss8 := step 1108 (prices 1108) (depths 2 2 0 2) (afterBuy 142 1 2 1)
def priceMiss9 (r : Option Permit) := step 1109 (prices 1109) ample (want 1109 r priceMiss8)
theorem limitPersists :
    let x:=priceMiss9 (request .d (hist 1109) true)
    audit x.slow=(.d,284,0,0,some ⟨.buy,1,259⟩) ∧ x.slow.now.job=.buyNew ad ∧
    x.slow.now.submittedAt=1107 ∧ x.slow.pending=some da := by
  simp only [request,ite_true,secondPermit.2];decide +kernel

#print axioms retarget_iff
#print axioms stepTrail
#print axioms twoBuyingNames
#print axioms limitPersists
end Switch
