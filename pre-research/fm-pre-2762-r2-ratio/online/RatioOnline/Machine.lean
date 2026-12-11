import Mathlib.Tactic

namespace RatioOnline

/-- 固定 A、B 两股；股数、价、现金分别按股、同一币种的最小货币单位每股、最小货币单位计。 -/
structure Quote where
  a : ℕ
  b : ℕ
  deriving DecidableEq, Repr

structure Report where
  px : Quote
  sharesA : ℕ
  sharesB : ℕ
  aheadB : Bool          -- 当拍外部地位评估，不从报价倒算
  changeToB : Bool       -- 当拍可见的、指向 B 的明显行业地位改变迹象
  sellCapacity : ℕ       -- 手
  buyCapacity : ℕ        -- 手
  deriving DecidableEq, Repr

def gap (o : Report) : Bool :=
  o.aheadB && decide (o.px.b * o.sharesB < o.px.a * o.sharesA)

/-- 读过去最后一次和眼前当拍；没有过去时不报告变动。 -/
def gapMoved (past : List Report) (now : Report) : Bool :=
  match past.getLast? with
  | none => false
  | some prev => gap prev != gap now

structure Policy where
  offer : List Report → Report → ℕ -- 确认后允许出售的上限（手），零表示等待
  enter : List Report → Report → Bool -- 允许在本拍递交买腿；可由外部技术规则实现

structure Config where
  lotA : ℕ
  lotB : ℕ
  feeA : ℕ
  feeB : ℕ
  deriving Repr

structure Ack where
  soldLots : ℕ
  boughtLots : ℕ
  deriving DecidableEq, Repr

structure Tick where
  report : Report
  ack : Ack
  deriving Repr

structure Book where
  cash : ℤ
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

structure Leg where
  units : ℕ
  price : ℕ
  fee : ℕ
  deriving DecidableEq, Repr

def gross (l : Leg) : ℕ := l.units * l.price

def sellBook (h : Book) (s : Leg) : Book :=
  ⟨h.cash + gross s - s.fee, h.a - s.units, h.b⟩

def buyBook (h : Book) (b : Leg) : Book :=
  ⟨h.cash - gross b - b.fee, h.a, h.b + b.units⟩

inductive Phase where
  | watching
  | selling (authorizedLots : ℕ)
  | funded (sale : Leg)
  | settled (sale buy : Leg)
  deriving DecidableEq, Repr

def account (initial : Book) : Phase → Book
  | .watching | .selling _ => initial
  | .funded s => sellBook initial s
  | .settled s b => buyBook (sellBook initial s) b

structure State where
  seen : List Report
  phase : Phase
  deriving DecidableEq, Repr

def init : State := ⟨[], .watching⟩

def arm (p : Policy) (h : List Report) (o : Report) : Phase → Phase
  | .watching =>
    let q := p.offer h o
    if o.changeToB && 0 < q then .selling q else .watching
  | other => other

def sell (c : Config) (h : Book) (t : Tick) : Phase → Phase
  | .selling q =>
    let k := t.ack.soldLots
    let s : Leg := ⟨k*c.lotA, t.report.px.a, c.feeA⟩
    if 0 < c.lotA ∧ 0 < t.report.px.a ∧ 0 < k ∧ k ≤ q ∧ k ≤ t.report.sellCapacity ∧
        (s.units : ℤ) ≤ h.a ∧ 0 ≤ (sellBook h s).cash then .funded s else .selling q
  | other => other

def buy (c : Config) (h : Book) (p : Policy) (seen : List Report) (t : Tick) : Phase → Phase
  | .funded s =>
    let l := t.ack.boughtLots
    let b : Leg := ⟨l*c.lotB, t.report.px.b, c.feeB⟩
    if p.enter seen t.report ∧ 0 < c.lotB ∧ 0 < t.report.px.b ∧
        0 < l ∧ l ≤ t.report.buyCapacity ∧ gross b ≤ gross s ∧
        0 ≤ (buyBook (sellBook h s) b).cash then .settled s b else .funded s
  | other => other

def step (c : Config) (initial : Book) (p : Policy) (st : State) (t : Tick) : State :=
  let authorized := arm p st.seen t.report st.phase
  let sale := sell c initial t authorized
  ⟨st.seen ++ [t.report], buy c initial p st.seen t sale⟩

def run (c : Config) (initial : Book) (p : Policy) (xs : List Tick) : State :=
  xs.foldl (step c initial p) init

/-- 任意共同输入前缀后的所有内部状态，包括已入账成交，一致。 -/
theorem prefix_causal (c : Config) (h : Book) (p : Policy) (pre x y : List Tick) :
    run c h p ((pre ++ x).take pre.length) = run c h p ((pre ++ y).take pre.length) := by
  simp

theorem resume (c : Config) (h : Book) (p : Policy) (pre xs : List Tick) :
    run c h p (pre ++ xs) = xs.foldl (step c h p) (run c h p pre) := by
  simp [run]

theorem order_only (p : Policy) (h : List Report) (o : Report) (no : o.changeToB = false) :
    arm p h o .watching = .watching := by simp [arm, no]

def solvent (h : Book) : Prop := 0 ≤ h.cash ∧ 0 ≤ h.a ∧ 0 ≤ h.b

private theorem arm_safe (p : Policy) (seen : List Report) (o : Report) (initial : Book)
    (ph : Phase) (old : solvent (account initial ph)) : solvent (account initial (arm p seen o ph)) := by
  cases ph <;> simp only [arm]
  · split <;> exact old
  all_goals exact old

private theorem sell_safe (c : Config) (h : Book) (t : Tick) (ph : Phase)
    (old : solvent (account h ph)) : solvent (account h (sell c h t ph)) := by
  cases ph with
  | watching | funded | settled => exact old
  | selling q =>
    simp only [sell]
    split_ifs with valid
    · rcases valid with ⟨_,_,_,_,_,available,money⟩
      exact ⟨money,sub_nonneg.mpr available,old.2.2⟩
    · exact old

private theorem buy_safe (c : Config) (h : Book) (p : Policy) (seen : List Report)
    (t : Tick) (ph : Phase) (old : solvent (account h ph)) :
    solvent (account h (buy c h p seen t ph)) := by
  cases ph with
  | watching | selling | settled => exact old
  | funded s =>
    simp only [buy]
    split_ifs with valid
    · rcases valid with ⟨_,_,_,_,_,_,money⟩
      exact ⟨money,old.2.1,add_nonneg old.2.2 (Int.natCast_nonneg _)⟩
    · exact old

/-- 每个可见前缀都保持非负现金与双股非负持仓，包括错单、缺成交及卖成买未成。 -/
theorem solvent_run (c : Config) (h : Book) (p : Policy) (ts : List Tick) (capital : solvent h) :
    solvent (account h (run c h p ts).phase) := by
  have every (xs : List Tick) (st : State) (valid : solvent (account h st.phase)) :
      solvent (account h (xs.foldl (step c h p) st).phase) := by
    induction xs generalizing st with
    | nil => exact valid
    | cons t xs ih =>
      apply ih
      exact buy_safe _ _ _ _ _ _ (sell_safe _ _ _ _ (arm_safe _ _ _ _ _ valid))
  exact every ts init capital

end RatioOnline
