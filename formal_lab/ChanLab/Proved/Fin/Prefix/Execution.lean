module

public import ChanLab.Proved.Fin.Expiry.Renewal

/-! # 单一承载重：以到期执行器的两腿为边界衔接多个合约
金额为同一币种；price、strike、spot 为每股金额，mult 为股/张。 -/
namespace ChanLab.Fin.Prefix
open ExpiryRenewal
open ChanLab.Signal.AmericanCRR

@[expose] public section

structure Series where
  asset : Nat
  id : Nat
  maturity : Nat
  strike : ℚ
  mult : ℚ
  deriving DecidableEq

/-- 一本账只持当前合约；换约完成时滚动槽位，保持所有金额原值。 -/
structure Seat where
  series : Series
  b : Book
  vacant : b.newN = 0
  deriving DecidableEq

def Z (s : Seat) : Prop := s.b.netCost ≤ 0 ∧ 0 < s.b.oldN

structure Roll where
  t : Terms
  x : Fixing
  o : Order
  m : Market
  asset : Nat
  newStrike : ℚ
  newSpot : ℚ

def Roll.old (r : Roll) : Series :=
  ⟨r.asset, r.t.oldId, r.t.oldMaturity, r.t.oldStrike, r.t.oldMult⟩

def Roll.nextSeries (r : Roll) : Series :=
  ⟨r.asset, r.t.newId, r.t.newMaturity, r.newStrike, r.t.newMult⟩

def Roll.middle (r : Roll) (s : Seat) : Seat :=
  ⟨s.series, posted r.t r.x s.b, s.vacant⟩

def Roll.rekey (r : Roll) (out : Book) : Seat :=
  ⟨r.nextSeries, { out with oldN := out.newN, newN := 0 }, rfl⟩

/-- 已配对或拟配对时的最终投影；是否实际配对由 run 判定。 -/
def Roll.target (r : Roll) (s : Seat) : Seat :=
  r.rekey (boughtLeg r.t (posted r.t r.x s.b) r.o)

def Roll.bill (r : Roll) (s : Seat) := premium r.t r.o - proceeds r.t r.x s.b

/-- 时间价值与实际新约执行价及成交参考价匹配。不要求时间价值严格为正。 -/
def Roll.tvBill (r : Roll) : ℚ :=
  r.o.qty * r.t.newMult * (r.o.price - callIntrinsic r.newStrike r.newSpot)

def Roll.matched (r : Roll) (s : Seat) : Prop :=
  r.o.qty = s.b.oldN ∧ r.t.newMult = r.t.oldMult ∧
  r.newStrike = r.t.oldStrike ∧ r.newSpot = r.x.spot ∧ r.o.atTime = r.x.maturity

/-- 普通成交的准确意图、时段、政策/容量、对手方可全量成交及适用预算由外部共同核实。
这些输入不生产信号或授权；本投影另查合约、数量、价费、持仓与现金。 -/
structure Fill where
  series : Series
  qty : Nat
  price : ℚ
  fee : ℚ
  otherGates : Bool

def Fill.gross (f : Fill) : ℚ := f.qty * f.series.mult * f.price

def Fill.valid (f : Fill) (s : Seat) : Prop :=
  f.otherGates = true ∧ f.series = s.series ∧ 0 < f.qty ∧ 0 < f.series.mult ∧
  0 < f.price ∧ 0 ≤ f.fee

inductive Action where
  | buy (f : Fill)
  | sell (f : Fill)
  | withdraw (amount : ℚ) (authorized : Bool)
  | expiry (r : Roll)
  | pair (r : Roll)

/-- expiry 是真实单列结算（也包括续买被拒后唯一落账的部分），不是预订的回款。 -/
def Action.trial (a : Action) (s : Seat) : Seat :=
  match a with
  | .buy f => ⟨s.series, { s.b with
      oldN := s.b.oldN + f.qty, bought := s.b.bought + f.gross, fees := s.b.fees + f.fee,
      cash := s.b.cash - (f.gross + f.fee) }, s.vacant⟩
  | .sell f => ⟨s.series, { s.b with
      oldN := s.b.oldN - f.qty, received := s.b.received + f.gross, fees := s.b.fees + f.fee,
      cash := s.b.cash + f.gross - f.fee }, s.vacant⟩
  | .withdraw w _ => ⟨s.series, { s.b with
      withdrawn := s.b.withdrawn + w, cash := s.b.cash - w }, s.vacant⟩
  | .expiry r => r.middle s
  | .pair r => r.target s

def Action.other (a : Action) (s : Seat) : Prop :=
  match a with
  | .buy f => f.valid s
  | .sell f => f.valid s ∧ f.qty ≤ s.b.oldN
  | .withdraw w auth => auth = true ∧ 0 ≤ w
  | .expiry r => r.old = s.series ∧ due r.t r.x s.b
  | .pair r => r.old = s.series ∧ due r.t r.x s.b ∧
      nonCash r.t r.x (posted r.t r.x s.b) r.o r.m

/-- 完成整项原意图；强制结算无需余额。被拒的 pair 不能用 expiry 偷换意图。 -/
def Action.filled (a : Action) (s : Seat) : Prop :=
  match a with
  | .pair r => r.old = s.series ∧ (run r.t r.x s.b r.o r.m).1 = .paired
  | .expiry r => r.old = s.series ∧ due r.t r.x s.b
  | _ => a.other s ∧ 0 ≤ (a.trial s).b.cash

/-- 中途强制结算若产生应付，实际仍登记；另外记录是否无应付。 -/
def Action.noArrears (a : Action) (s : Seat) : Prop :=
  match a with
  | .expiry r | .pair r => 0 ≤ (r.middle s).b.cash
  | _ => True

/-- 按原顺序逐腿，而不是把后面的卖款拿来预支。 -/
def Action.legEnds (a : Action) (s : Seat) : List Seat :=
  match a with
  | .pair r => [r.middle s, r.target s]
  | _ => [a.trial s]

def Action.bill (a : Action) (s : Seat) : ℚ :=
  match a with | .pair r => r.bill s | _ => 0

def Action.otherFlow (a : Action) (s : Seat) : ℚ :=
  match a with
  | .buy f => - f.gross
  | .sell f => f.gross
  | .expiry r => proceeds r.t r.x s.b
  | _ => 0

def Action.fee (a : Action) : ℚ :=
  match a with
  | .buy f | .sell f => f.fee
  | .pair r => r.x.fee + r.o.buyFee
  | .expiry r => r.x.fee
  | .withdraw .. => 0

instance (s : Seat) : Decidable (Z s) := by unfold Z; infer_instance
instance (f : Fill) (s : Seat) : Decidable (f.valid s) := by unfold Fill.valid; infer_instance
instance (a : Action) (s : Seat) : Decidable (a.other s) := by
  cases a <;> unfold Action.other <;> infer_instance
instance (a : Action) (s : Seat) : Decidable (a.filled s) := by
  cases a <;> unfold Action.filled <;> infer_instance

/-- 失败即返回真实已入账状态。到期吻合而买腿失败时保留 run 的结算，
并不把之前全量拟成交序列改成减量方案。 -/
def Action.execute (a : Action) (s : Seat) : Bool × Seat :=
  match a with
  | .pair r =>
    if r.old = s.series then
      let out := run r.t r.x s.b r.o r.m
      match out.1 with
      | .paired => (true, r.rekey out.2)
      | .expiryOnly => (false, r.middle s)
      | .ignored => (false, s)
    else (false, s)
  | _ => if a.filled s then (true, a.trial s) else (false, s)

end

public section

/-- 直接使用第五车的实际新买金额与旧到期回款，允许非同量、非同乘数。 -/
theorem roll_amount (r : Roll) (s : Seat) :
    (r.target s).b.netCost - s.b.netCost =
      r.o.qty * r.t.newMult * r.o.price -
      s.b.oldN * r.t.oldMult * callIntrinsic r.t.oldStrike r.x.spot + (r.x.fee + r.o.buyFee) := by
  dsimp [Roll.target, Roll.rekey, boughtLeg, posted, Book.netCost, proceeds, premium]; ring

/-- 单步实际为真当且仅当原意图完成；这时试算与实际输出逐字段相同。 -/
theorem execute_receipt (a : Action) (s : Seat) :
    ((a.execute s).1 = true ↔ a.filled s) ∧
    (a.filled s → (a.execute s).2 = a.trial s) := by
  cases a with
  | pair r =>
    by_cases hs : r.old = s.series
    · by_cases hd : due r.t r.x s.b
      · cases he : (run r.t r.x s.b r.o r.m).1 <;>
          simp [Action.execute, hs, he, Action.filled, Action.trial]
        rw [((branch_receipts _ _ _ _ _ hd).2 he).1]; rfl
      · have he : run r.t r.x s.b r.o r.m = (.ignored, s.b) := by simp [run, hd]
        simp [Action.execute, hs, he, Action.filled]
    · simp [Action.execute, hs, Action.filled]
  | _ => simp only [Action.execute]; split <;> simp_all
/-- 从中间观察（当时只能算未配对回款）转到成功配对，增量只有新买款与买费。 -/
theorem reclassify (r : Roll) (s : Seat) :
    ¬ Z (r.middle s) ∧
    (r.middle s).b.netCost = s.b.netCost - proceeds r.t r.x s.b + r.x.fee ∧
    (r.target s).b.netCost = (r.middle s).b.netCost + premium r.t r.o + r.o.buyFee := by
  refine ⟨fun h => Nat.not_lt_zero _ h.2, ?_, ?_⟩ <;>
    dsimp [Roll.target, Roll.rekey, Roll.middle, posted, boughtLeg, Book.netCost] <;> ring

theorem step_cash (a : Action) (s : Seat) (ho : a.other s) :
    a.filled s ∧ a.noArrears s ↔ ∀ u ∈ a.legEnds s, 0 ≤ u.b.cash := by
  cases a with
  | pair r =>
    obtain ⟨hc, hd, hn⟩ := ho
    simp only [Action.filled, hc, true_and, Action.noArrears, Action.legEnds, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [paired_iff _ _ _ _ _ hd]
    simp only [hn, true_and]
    change (_ ≤ _ ∧ 0 ≤ (posted r.t r.x s.b).cash) ↔
      (0 ≤ (posted r.t r.x s.b).cash ∧ 0 ≤ (boughtLeg r.t (posted r.t r.x s.b) r.o).cash)
    simp only [posted, boughtLeg]; constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith
  | expiry r =>
    simpa [Action.filled, Action.noArrears, Action.legEnds, Action.trial, ho, Action.other] using
      and_iff_right_of_imp (fun (_ : 0 ≤ (r.middle s).b.cash) => ho)
  | buy f => simp [Action.filled, Action.noArrears, Action.legEnds, ho]
  | sell f => simp [Action.filled, Action.noArrears, Action.legEnds, ho]
  | withdraw w p => simp [Action.filled, Action.noArrears, Action.legEnds, ho]

end
end ChanLab.Fin.Prefix
