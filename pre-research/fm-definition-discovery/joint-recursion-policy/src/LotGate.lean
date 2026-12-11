import Policies
namespace Joint
/-- 压力测试的备选合同：每张100股、张数为整数、两叶每股以整元结算。
    含这两叶上同标的整元行权价的欧式看涨/看跌；不输入任何期权报价。 -/
structure Leg where
  contracts : ℤ
  unitEnd : Bool → ℤ
def units (ls : List Leg) (z : Bool) : ℤ :=
  (ls.map (fun l=>l.contracts * l.unitEnd z)).sum
def profitTarget (δ : ℤ) (z : Bool) : ℚ := (δ:ℚ)*(forkPrice z-142)
def Exact (δ : ℤ) := ∃ (cash : ℚ) (ls : List Leg), ∀ z,
  cash+100*(units ls z : ℚ)=profitTarget δ z

theorem lotNecessary (δ : ℤ) (h : Exact δ) : (100:ℤ) ∣ 6*δ := by
  obtain ⟨c,ls,h⟩ := h
  have up:=h true;have dn:=h false
  change c+100*(units ls true : ℚ)=(δ:ℚ)*(145-142) at up
  change c+100*(units ls false : ℚ)=(δ:ℚ)*(139-142) at dn
  refine ⟨units ls true - units ls false,?_⟩
  have r : (6:ℚ)*δ=100*((units ls true:ℚ)-(units ls false:ℚ)) := by linarith
  exact_mod_cast r
theorem rejectBoth : ¬Exact 1 ∧ ¬Exact (-1) := by
  constructor <;> intro h <;> have non := lotNecessary _ h <;> omega

inductive InstrumentReceipt | keepStock | rejectLotUseStock deriving DecidableEq,Repr
def receipt (m : Move) : InstrumentReceipt :=
  match m with | .stay => .keepStock | _ => .rejectLotUseStock
-- 不把必要的整数条件当作充分条件；本策略只问 ±1，每次拒绝都有实际障碍。
def deltaFast : Move → ℤ | .addFast => 1 | .trimFast => -1 | .stay => 0
theorem rejected (m : Move) (h : receipt m=.rejectLotUseStock) :
    ¬Exact (deltaFast m) ∧ ¬Exact (-deltaFast m) := by
  cases m with
  | addFast => exact rejectBoth
  | trimFast => simpa [deltaFast] using And.intro rejectBoth.2 rejectBoth.1
  | stay => contradiction

-- 同一个实收前缀、同一资产地址上先选载体，再以原生盘口执行正股。
def dispatch (π : Rule) (h : History) (s : Stock) (b : Pair FundFills.Book) :
    Option (InstrumentReceipt × Held) := do
  if paths h != [s] then none else
    let p ← (h (.single s)).getLast?
    let m := π h b
    return (receipt m,⟨s,entry m b p⟩)
theorem dispatchStock (π : Rule) (h : History) (s : Stock) (b : Pair FundFills.Book) :
    (dispatch π h s b).map Prod.snd=enter π h s b := by
  unfold dispatch enter;split
  · rfl
  · cases (h (.single s)).getLast? <;> rfl
theorem gateAt (z : Bool) :
    (dispatch (fixed .addFast) (history z 1104) .a (initial z 142)).map Prod.fst=
      some .rejectLotUseStock := by simp [dispatch,onlyPath,lastQuote z _ 1103,fixed,receipt]
#print axioms lotNecessary
#print axioms rejected
#print axioms dispatchStock
end Joint
