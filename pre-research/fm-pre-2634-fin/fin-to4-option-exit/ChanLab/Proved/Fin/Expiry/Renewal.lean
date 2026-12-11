module

public import ChanLab.Proved.Signal.AmericanCRR

/-! # #2761：同一重的现金结算长看涨，先结算，再查新约买腿
单一固定旧约与一个不同的目标新约，张数不相加。状态是这两腿和本重账的投影；
后续其他事件、实时交易或权限签发不属于模型。 -/

namespace ChanLab.Fin.ExpiryRenewal
open ChanLab.Signal.AmericanCRR

@[expose] public section

structure Book where
  oldN : Nat
  newN : Nat
  bought : ℚ
  received : ℚ
  fees : ℚ
  cash : ℚ
  principal : ℚ
  withdrawn : ℚ
  deriving DecidableEq

def Book.netCost (b : Book) : ℚ := b.bought - b.received + b.fees
def Book.balanced (b : Book) : Prop := b.cash + b.netCost + b.withdrawn = b.principal

/-- 两约的标识与条款；以张为数、股/张为乘数、元/股为报价。 -/
structure Terms where
  oldId : Nat
  newId : Nat
  oldMaturity : Nat
  newMaturity : Nat
  oldStrike : ℚ
  oldMult : ℚ
  newMult : ℚ
  different : oldId ≠ newId
  later : oldMaturity < newMaturity
  oldMult_pos : 0 < oldMult
  newMult_pos : 0 < newMult

/-- 已从清算方取得的旧约到期事实，不是交易指令。fee 是整笔不可放弃费用。 -/
structure Fixing where
  contract : Nat
  maturity : Nat
  spot : ℚ
  fee : ℚ
  fee_nonneg : 0 ≤ fee

def due (t : Terms) (x : Fixing) (b : Book) : Prop :=
  x.contract = t.oldId ∧ x.maturity = t.oldMaturity ∧ 0 < b.oldN

instance (t : Terms) (x : Fixing) (b : Book) : Decidable (due t x b) := inferInstanceAs
  (Decidable (_ ∧ _ ∧ _))

def proceeds (t : Terms) (x : Fixing) (b : Book) : ℚ :=
  b.oldN * t.oldMult * callIntrinsic t.oldStrike x.spot

/-- 只在匹配到期事实时调用；不查授权或余额。负 cash 单列为应付尾，不表示允许透支买入。 -/
def posted (t : Terms) (x : Fixing) (b : Book) : Book :=
  { b with oldN := 0, received := b.received + proceeds t x b, fees := b.fees + x.fee, cash := b.cash + proceeds t x b - x.fee }

/-- 续买申请绑定合约、张数、政策版本、可执行时刻及实际整笔费用和单价。
Market.opened/firmFull 表示输入端确认该时刻可执行该笔完整数量，不从未来行情反推。 -/
structure Order where
  contract : Nat
  version : Nat
  atTime : Nat
  qty : Nat
  price : ℚ
  buyFee : ℚ
  deriving DecidableEq

/-- 由上游已经验证的输入。none 表示无有效授权或目标合约容量未知；
permitted 是签发给本重当前前缀的确切意图。cap 是 (contract,version) 的张数上限。 -/
structure Market where
  permitted : Option Order
  contract : Nat
  version : Nat
  asOf : Nat
  cap : Option Nat
  lot : Nat
  opened : Bool
  firmFull : Bool
  deriving DecidableEq

def premium (t : Terms) (o : Order) : ℚ := o.qty * t.newMult * o.price

/-- 不读账本的订单条件：当时授权、市场、委托量整手及价费。 -/
def actionable (t : Terms) (x : Fixing) (o : Order) (m : Market) : Prop :=
  m.permitted = some o ∧ o.contract = t.newId ∧ m.contract = o.contract ∧
  m.version = o.version ∧ m.asOf = o.atTime ∧ x.maturity ≤ o.atTime ∧
  o.atTime < t.newMaturity ∧ m.opened = true ∧ m.firmFull = true ∧
  0 < o.qty ∧ 0 < m.lot ∧ m.lot ∣ o.qty ∧ 0 < o.price ∧ 0 ≤ o.buyFee

instance (t : Terms) (x : Fixing) (o : Order) (m : Market) :
    Decidable (actionable t x o m) := by unfold actionable; infer_instance

/-- 续买还须让成交后的目标持仓满足当期整手，并且不超过已知容量。 -/
def nonCash (t : Terms) (x : Fixing) (b : Book) (o : Order) (m : Market) : Prop :=
  actionable t x o m ∧ m.lot ∣ (b.newN + o.qty) ∧
  (m.cap.map (fun cap => decide (b.newN + o.qty ≤ cap))) = some true

instance (t : Terms) (x : Fixing) (b : Book) (o : Order) (m : Market) :
    Decidable (nonCash t x b o m) := by unfold nonCash; infer_instance

def boughtLeg (t : Terms) (b : Book) (o : Order) : Book :=
  { b with newN := b.newN + o.qty, bought := b.bought + premium t o, fees := b.fees + o.buyFee, cash := b.cash - (premium t o + o.buyFee) }

inductive Trace where | ignored | expiryOnly | paired deriving DecidableEq

/-- 顺序处理同一次到期与拟续买；新腿失败只返回已结算的账。
这个打包接口的重复调用只用于同一到期事实去重，不阻断后来另有授权的独立买单。 -/
def run (t : Terms) (x : Fixing) (b : Book) (o : Order) (m : Market) : Trace × Book :=
  if due t x b then
    let s := posted t x b
    if nonCash t x s o m ∧ premium t o + o.buyFee ≤ s.cash then
      (.paired, boughtLeg t s o)
    else (.expiryOnly, s)
  else (.ignored, b)

end

public section

/-- 收到真实到期后清空旧仓；即使后续给出不同的新单，重放相同到期事实也不再收费、买入。 -/
theorem settle_once (t : Terms) (x : Fixing) (b : Book) (o o' : Order) (m m' : Market)
    (h : due t x b) :
    (run t x b o m).2.oldN = 0 ∧
    run t x (run t x b o m).2 o' m' = (.ignored, (run t x b o m).2) := by
  have hz : (run t x b o m).2.oldN = 0 := by
    simp only [run, ite_eq_left h]; split <;> rfl
  have hn : ¬ due t x (run t x b o m).2 := by simp [due, hz]
  exact ⟨hz, by rw [run, ite_eq_right hn]⟩

/-- 续买既要委托量和成交后持仓均整手、其余非现金条件齐备，又要结算前现金覆盖净账单。 -/
theorem paired_iff (t : Terms) (x : Fixing) (b : Book) (o : Order) (m : Market)
    (h : due t x b) :
    (run t x b o m).1 = .paired ↔
      nonCash t x (posted t x b) o m ∧
      premium t o + o.buyFee + x.fee - proceeds t x b ≤ b.cash := by
  simp only [run, ite_eq_left h]
  split
  · rename_i hg
    exact ⟨fun _ => ⟨hg.1, by have := hg.2; change _ ≤ b.cash + proceeds t x b - x.fee at this; linarith⟩,
      fun _ => rfl⟩
  · rename_i hg
    refine ⟨fun hn => by contradiction, fun hr => False.elim (hg ⟨hr.1, ?_⟩)⟩
    change _ ≤ b.cash + proceeds t x b - x.fee
    linarith [hr.2]

/-- 是否续买只改变新腿：拒买返回完整结算，准买返回两腿实账且余额非负，费用逐笔各一次。 -/
theorem branch_receipts (t : Terms) (x : Fixing) (b : Book) (o : Order) (m : Market)
    (h : due t x b) :
    let out := run t x b o m
    (out.1 ≠ .paired → out = (.expiryOnly, posted t x b)) ∧
    (out.1 = .paired → out.2 = boughtLeg t (posted t x b) o ∧
      0 ≤ out.2.cash ∧ out.2.fees = b.fees + x.fee + o.buyFee) := by
  simp only [run, ite_eq_left h]
  split
  · rename_i hg
    exact ⟨fun hn => False.elim (hn rfl), fun _ => ⟨rfl, sub_nonneg.mpr hg.2, rfl⟩⟩
  · exact ⟨fun _ => rfl, fun hf => by contradiction⟩

/-- 价外零回款时仍登记整笔费用，结算后非负余额当且仅当已预留该费。 -/
theorem otm_receipt (t : Terms) (x : Fixing) (b : Book) (h : x.spot ≤ t.oldStrike) :
    proceeds t x b = 0 ∧ (posted t x b).received = b.received ∧
    (posted t x b).cash = b.cash - x.fee ∧ (posted t x b).fees = b.fees + x.fee ∧
    (0 ≤ (posted t x b).cash ↔ x.fee ≤ b.cash) := by
  simp [proceeds, callIntrinsic, max_eq_right (sub_nonpos.mpr h), posted, sub_nonneg]

/-- 到期旧仓张数、乘数、卖价若全为正，普通卖出回款必严格大于价外结算回款。 -/
theorem otm_not_positive_sale (t : Terms) (x : Fixing) (b : Book) (px : ℚ)
    (h : x.spot ≤ t.oldStrike) (hq : 0 < b.oldN) (hp : 0 < px) :
    proceeds t x b < (b.oldN : ℚ) * t.oldMult * px := by
  rw [(otm_receipt t x b h).1]
  exact mul_pos (mul_pos (Nat.cast_pos.mpr hq) t.oldMult_pos) hp

theorem run_balance (t : Terms) (x : Fixing) (b : Book) (o : Order) (m : Market)
    (h : b.balanced) : (run t x b o m).2.balanced := by
  have hs : (posted t x b).balanced := by
    unfold Book.balanced Book.netCost at *
    simp only [posted]
    linarith
  unfold run; split
  · dsimp only; split
    · unfold Book.balanced Book.netCost at hs ⊢
      simp only [boughtLeg]
      linarith
    · exact hs
  · exact h

/-- 原本金已全额提取且账守恒时，成功续买不会产生正的含费净成本。
拒买不满足这个前提，不能据此宣称仍有目标新仓。 -/
theorem paired_after_withdraw_cost (t : Terms) (x : Fixing) (b : Book) (o : Order) (m : Market)
    (h : due t x b) (hok : (run t x b o m).1 = .paired)
    (hbal : b.balanced) (hw : b.principal ≤ b.withdrawn) :
    (run t x b o m).2.netCost ≤ 0 := by
  obtain ⟨hr, hc, _⟩ := (branch_receipts t x b o m h).2 hok
  have hfinal := run_balance t x b o m hbal
  rw [hr] at hfinal hc ⊢
  unfold Book.balanced at hfinal
  change _ + _ + b.withdrawn = b.principal at hfinal
  linarith

end
end ChanLab.Fin.ExpiryRenewal
