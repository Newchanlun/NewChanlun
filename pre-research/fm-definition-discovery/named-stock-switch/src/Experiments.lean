import Market
namespace Switch
open Joint FundFills
-- 完整原生两拍。所有 0/1/2 股深度 × 三个实出资本（116/117/142）；
-- 也可用 fills_iff/acquire_iff 处理任意有理报价、资金与任意自然数深度。
def reserve (i : Fin 3) : ℚ := if i=0 then 116 else if i=1 then 117 else 142
theorem twoTicks (i supply demand : Fin 3) :
    bothAt .d (afterBuy (reserve i) 1 supply.val demand.val) ↔
    117≤reserve i ∧ 2≤supply.val ∧ 2≤demand.val := by
  revert i supply demand;decide +kernel

def audit (v : Lane) := (v.now.name,v.now.state.book.cash,inv v .a,inv v .d,v.now.state.live)
theorem successful : let x:=afterBuy 142 1 2 2
    audit x.fast=(.d,27,0,1,none) ∧ audit x.slow=(.d,25,0,1,none) := by decide +kernel
theorem oneYuan : let x:=afterBuy 116 1 2 2
    audit x.fast=(.d,27,0,1,none) ∧ audit x.slow=(.d,258,0,0,some ⟨.buy,1,259⟩) := by decide +kernel
theorem noPermit : let x:=step 1107 (prices 1107) ample (step 1106 (prices 1106) ample (start 142 none 1))
    audit x.fast=(.a,147,1,0,none) ∧ audit x.slow=(.a,145,1,0,none) := by decide +kernel
theorem noReset : let x:=start 142 (some ad) 0
    audit x.fast=(.a,147,1,0,none) ∧ audit x.slow=(.a,284,0,0,some ⟨.buy,1,139⟩) ∧
    x.slow.now.job=.oldPair 1104 ∧ x.slow.now.submittedAt=1105 := by decide +kernel
theorem lateAndMixed : let x:=afterBuy 142 0 2 2
    audit x.fast=(.d,27,0,1,none) ∧ audit x.slow=(.a,284,0,0,none) ∧
    bothAt .d (step 1108 (prices 1108) ample x) := by decide +kernel
theorem thin : let x:=afterBuy 142 1 2 1
    audit x.fast=(.d,27,0,1,none) ∧ audit x.slow=(.d,284,0,0,some ⟨.buy,1,259⟩) ∧
    bothAt .d (step 1108 (prices 1108) ample x) := by decide +kernel
def resident := step 1108 (prices 1108) ample (afterBuy 142 1 2 2)
def recheck (r : Option Permit) :=
  step 1109 (prices 1109) ample (want 1109 r resident)
def backSale (r : Option Permit) := step 1110 (prices 1110) ample (recheck r)
def backBuy (r : Option Permit) := step 1111 (prices 1111) ample (backSale r)
theorem again :
    let r:=request resident.fast.now.name (hist 1109) true
    bothAt .a (backBuy r) ∧ audit (backBuy r).fast=(.a,147,1,0,none) ∧
    audit (backBuy r).slow=(.a,145,1,0,none) := by
  have n : resident.fast.now.name=.d := by decide +kernel
  simp only [n,request,ite_true,secondPermit.2];decide +kernel

#print axioms beginActual
#print axioms twoTicks
#print axioms noReset
#print axioms again
end Switch
