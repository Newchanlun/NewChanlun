module

public import ChanLab.Proved.Fin.Prefix.Execution

/-! # 固定原意图与顺序：完整动作末的 Z 与逐腿现金门是两个判据 -/
namespace ChanLab.Fin.Prefix
open ExpiryRenewal

@[expose] public section

def finish (s : Seat) : List Action → Seat
  | [] => s
  | a :: tail => finish (a.trial s) tail

/-- 遇首次未足量完成的意图就停，带回已发生的结算或成交。 -/
def runFixed (s : Seat) : List Action → Bool × Seat
  | [] => (true, s)
  | a :: tail => let (ok,u) := a.execute s
                 if ok then runFixed u tail else (false, u)

/-- 依序对原量试算；例如配对回款按真正到期的那一刻的存量计算。 -/
def sumBy (f : Action → Seat → ℚ) (s : Seat) : List Action → ℚ
  | [] => 0
  | a :: tail => f a s + sumBy f (a.trial s) tail

def along (p : Action → Seat → Prop) (s : Seat) : List Action → Prop
  | [] => True
  | a :: tail => p a s ∧ along p (a.trial s) tail

def legs (s : Seat) : List Action → List Seat
  | [] => []
  | a :: tail => a.legEnds s ++ legs (a.trial s) tail

def Action.matched : Action → Seat → Prop
  | .pair r, s => r.matched s
  | _, _ => True

def Action.tv : Action → Seat → ℚ
  | .pair r, _ => r.tvBill
  | _, _ => 0

/-- 截至逐腿时点的累计净资金消耗：含价费净成本增量，加已经提取的金额增量。 -/
def need (s u : Seat) : ℚ := (u.b.netCost - s.b.netCost) + (u.b.withdrawn - s.b.withdrawn)

def peakNeed (s : Seat) (xs : List Action) : ℚ :=
  ((legs s xs).map (need s)).foldr max 0

end

public section

/-- 任取完整动作前缀，同一笔费用只出现在实际 F 的增量；未配对到期只在毛回款中。 -/
theorem receipt_sum (s : Seat) (xs : List Action) :
    (finish s xs).b.netCost = s.b.netCost + sumBy Action.bill s xs - sumBy Action.otherFlow s xs +
      ((finish s xs).b.fees - s.b.fees) ∧
    (finish s xs).b.fees - s.b.fees = sumBy (fun a _ => a.fee) s xs := by
  have deltas (a : Action) (s : Seat) :
      (a.trial s).b.netCost = s.b.netCost + a.bill s - a.otherFlow s + a.fee ∧
      (a.trial s).b.fees = s.b.fees + a.fee := by
    cases a <;> dsimp [Action.trial, Action.bill, Action.otherFlow, Action.fee,
      Roll.bill, Roll.target, Roll.middle, Roll.rekey, boughtLeg, posted, Book.netCost] <;>
      constructor <;> ring
  induction xs generalizing s with
  | nil => simp [finish, sumBy]
  | cons a xs ih =>
    obtain ⟨c, f⟩ := ih (a.trial s)
    obtain ⟨ac, af⟩ := deltas a s
    simp only [finish, sumBy]; constructor <;> linarith

/-- 对任意前缀应用此式即可把该前缀的实际净账单代为 Σ qd·tv。
同量、同乘数、同执行价、同标的同参考价同时点是充分条件，不是等式成立的必要条件。 -/
theorem matched_sum (s : Seat) (xs : List Action) (h : along Action.matched s xs) :
    sumBy Action.bill s xs = sumBy Action.tv s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rcases h with ⟨ha,ht⟩
    simp only [sumBy, ih _ ht, add_left_inj]
    cases a <;> try rfl
    rcases ha with ⟨hq, hm, hk, hs, _⟩
    simp only [Action.bill, Action.tv, Roll.bill, Roll.tvBill, proceeds, premium, hq, hm, hk, hs]; ring

/-- 原顺序的每个逐腿时点都保留守恒账与不变的本金。 -/
theorem leg_balance (s : Seat) (xs : List Action) (hb : s.b.balanced) :
    ∀ u ∈ s :: legs s xs, u.b.balanced ∧ u.b.principal = s.b.principal := by
  have regular (a : Action) (s : Seat) (hb : s.b.balanced) :
      (a.trial s).b.balanced ∧ (a.trial s).b.principal = s.b.principal ∧
      ∀ u ∈ a.legEnds s, u.b.balanced ∧ u.b.principal = s.b.principal := by
    unfold Book.balanced Book.netCost at *
    cases a <;> simp [Action.trial, Action.legEnds, Roll.middle, Roll.target, Roll.rekey,
      posted, boughtLeg] <;> (repeat' constructor) <;> linarith
  induction xs generalizing s with
  | nil => simpa [legs] using hb
  | cons a xs ih =>
    obtain ⟨hb', hp, hs⟩ := regular a s hb
    have ht := ih (a.trial s) hb'
    intro u hu
    simp only [legs, List.mem_cons, List.mem_append] at hu
    rcases hu with rfl | hl | hr
    · exact ⟨hb, rfl⟩
    · exact hs _ hl
    · obtain ⟨hb'', hp'⟩ := ht u (List.mem_cons_of_mem _ hr)
      exact ⟨hb'', hp'.trans hp⟩

/-- 逐项可完成当且仅当实际执行器跑完整段并返回试算的同一末账。 -/
theorem execute_path (s : Seat) (xs : List Action) :
    runFixed s xs = (true, finish s xs) ↔ along Action.filled s xs := by
  induction xs generalizing s with
  | nil => simp [runFixed, finish, along]
  | cons a xs ih =>
    obtain ⟨hflag, hu⟩ := execute_receipt a s
    cases he : a.execute s with
    | mk ok u =>
      rw [he] at hflag hu
      cases ok
      · simp [runFixed, he, along, ← hflag]
      · have hf : a.filled s := hflag.mp rfl
        have heq : u = a.trial s := hu hf
        simp [runFixed, he, heq, finish, along, hf, ih]

/-- 对已经原量完成的动作序列，判定实际执行每个完整动作前缀（含起点）是否处于 Z。 -/
theorem actual_ends_Z (s : Seat) (xs : List Action) (observe : Nat → Prop)
    (h : (runFixed s xs) = (true, finish s xs)) :
    (∀ i ≤ xs.length, observe i → Z (runFixed s (xs.take i)).2) ↔
    ∀ i ≤ xs.length, observe i → let p := xs.take i; let u := finish s p
      0 < u.b.oldN ∧ sumBy Action.otherFlow s p - s.b.netCost ≥
        sumBy Action.bill s p + (u.b.fees - s.b.fees) := by
  have along_take (p : Action → Seat → Prop) (s : Seat) (xs : List Action)
      (h : along p s xs) (i : Nat) : along p s (xs.take i) := by
    induction xs generalizing s i with
    | nil => simp [along]
    | cons a xs ih =>
      cases i with
      | zero => trivial
      | succ i => exact ⟨h.1, ih _ h.2 _⟩
  have he (i : Nat) := (execute_path s (xs.take i)).2 (along_take _ _ _ ((execute_path s xs).1 h) i)
  simp only [he]; apply forall_congr'; intro i; apply forall_congr'; intro _
  apply forall_congr'; intro _; unfold Z
  have hc := (receipt_sum s (xs.take i)).1
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> first | assumption | linarith

/-- 完整原量执行并不产生到期欠款，当且仅当试算每个逐腿前缀（含起点）的现金非负。
左端的账是实际执行器输出，不是只看期末余额。 -/
theorem run_cash_iff (s : Seat) (xs : List Action) (ho : along Action.other s xs) :
    (0 ≤ s.b.cash ∧ runFixed s xs = (true, finish s xs) ∧ along Action.noArrears s xs) ↔
    ∀ u ∈ s :: legs s xs, 0 ≤ u.b.cash := by
  have along_and (p q : Action → Seat → Prop) (s : Seat) (xs : List Action) :
      along (fun a u => p a u ∧ q a u) s xs ↔ along p s xs ∧ along q s xs := by
    induction xs generalizing s with
    | nil => simp [along]
    | cons a xs ih => simp only [along,ih]; tauto
  have cash_prefix_iff (s : Seat) (xs : List Action) (ho : along Action.other s xs) :
      (0 ≤ s.b.cash ∧ along (fun a u => a.filled u ∧ a.noArrears u) s xs) ↔
      ∀ u ∈ s :: legs s xs, 0 ≤ u.b.cash := by
    suffices h : along (fun a u => a.filled u ∧ a.noArrears u) s xs ↔
        ∀ u ∈ legs s xs, 0 ≤ u.b.cash by simp [h]
    induction xs generalizing s with
    | nil => simp [along, legs]
    | cons a xs ih =>
      rcases ho with ⟨ha,ht⟩
      simp only [along, legs, step_cash a s ha, ih _ ht, List.mem_append]
      constructor
      · rintro ⟨l,r⟩ u (hu|hu)
        · exact l _ hu
        · exact r _ hu
      · intro h; exact ⟨fun u hu => h u (.inl hu), fun u hu => h u (.inr hu)⟩
  rw [execute_path, ← along_and, cash_prefix_iff s xs ho]

/-- 同币种、无新增注资且初账守恒时，逐腿现金用同一初始本金与当时流出额刻画。 -/
theorem cash_as_cost (s : Seat) (xs : List Action) (hb : s.b.balanced) :
    (∀ u ∈ s :: legs s xs, 0 ≤ u.b.cash) ↔
    ∀ u ∈ s :: legs s xs, u.b.netCost ≤ s.b.principal - u.b.withdrawn := by
  apply forall_congr'; intro u; apply forall_congr'; intro hu
  obtain ⟨hu', hp⟩ := leg_balance s xs hb u hu
  unfold Book.balanced at hu'
  constructor <;> intro h <;> linarith

/-- 真正需要的期初可用现金是最大逐腿资金消耗（下限 0），不是终点净支出；
没有新增注资，原始序列、报价、费、数量与其他门固定。 -/
theorem reserve_iff (s : Seat) (xs : List Action) (hb : s.b.balanced)
    (ho : along Action.other s xs) :
    (0 ≤ s.b.cash ∧ runFixed s xs = (true, finish s xs) ∧ along Action.noArrears s xs) ↔
    peakNeed s xs ≤ s.b.cash := by
  have peak_le (l : List ℚ) (c : ℚ) :
      l.foldr max 0 ≤ c ↔ 0 ≤ c ∧ ∀ x ∈ l, x ≤ c := by
    induction l with
    | nil => simp
    | cons a l ih => simp [max_le_iff, ih, and_left_comm]
  rw [run_cash_iff _ _ ho, peakNeed, peak_le]
  simp only [List.mem_cons, forall_eq_or_imp, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  apply and_congr_right; intro _
  apply forall_congr'; intro u; apply forall_congr'; intro hu
  obtain ⟨hb', hp⟩ := leg_balance s xs hb u (List.mem_cons_of_mem _ hu)
  unfold Book.balanced at hb hb'; unfold need
  constructor <;> intro h <;> linarith

/-- 附加一笔已获授权的期初提取 w（不再注资）。其余门须按提取后的状态核实。
提取与原序列都原量完成且无应付，当且仅当 w 不超过真实余额扣除逐腿峰值储备。 -/
theorem advance_iff (s : Seat) (xs : List Action) (w : ℚ) (hw : 0 ≤ w)
    (hb : s.b.balanced) (ho : along Action.other ((Action.withdraw w true).trial s) xs) :
    let a := Action.withdraw w true
    let v := a.trial s
    (a.execute s = (true,v) ∧ runFixed v xs = (true, finish v xs) ∧ along Action.noArrears v xs)
      ↔ w ≤ s.b.cash - peakNeed s xs := by
  let shift := (Action.withdraw w true).trial
  have step (a : Action) (u : Seat) :
      a.trial (shift u) = shift (a.trial u) ∧
      a.legEnds (shift u) = (a.legEnds u).map shift := by
    cases a <;> simp only [shift, Action.trial, Action.legEnds, Roll.middle, Roll.rekey, Roll.target,
      posted, boughtLeg, proceeds, List.map_cons, List.map_nil] <;> ring_nf <;> constructor <;> trivial
  have law (u : Seat) (ys : List Action) : legs (shift u) ys = (legs u ys).map shift := by
    induction ys generalizing u with
    | nil => rfl
    | cons a ys ih => simp only [legs, List.map_append, (step a u).1, (step a u).2, ih]
  have invariant (u : Seat) : need (shift s) (shift u) = need s u := by
    dsimp [shift, need, Action.trial, Book.netCost]; ring
  have pe : peakNeed (shift s) xs = peakNeed s xs := by
    simp only [peakNeed, law, List.map_map, Function.comp_def, invariant]
  have hbal : (shift s).b.balanced := by
    have h := leg_balance s [.withdraw w true] hb (shift s) (by simp [legs, Action.legEnds, shift])
    exact h.1
  have one : (Action.withdraw w true).execute s = (true,shift s) ↔ 0 ≤ (shift s).b.cash := by
    simp [Action.execute, Action.filled, Action.other, shift, hw, ite_eq_left_iff]
  dsimp only
  rw [one, reserve_iff _ _ hbal ho, pe]
  change (peakNeed s xs ≤ s.b.cash - w ↔ w ≤ s.b.cash - peakNeed s xs)
  constructor <;> intro h <;> linarith

end
end ChanLab.Fin.Prefix
