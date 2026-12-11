module

public import ChanLab.Proved.Xsec.ParitySwap
public import Mathlib.Algebra.Order.Ring.Int

/-! # 从实际回报读取换股账户

本研究选择同一币种的正整手交易、成交时才收取固定费用、一笔卖单和一笔买单。
未接纳的回报不动仓；卖成而买不成则保留已减的旧股和所得现金。卖出授权签发后保留，
买入许可逐拍重读。在纯模拟中使用 readTick 续接状态，或用 run 重播整段输入。
-/

open ChanLab.Xsec.ParitySwap
namespace ChanLab.Fin.ParitySwap

@[expose] public section

/-- 在公开观察之外，场所还公布两侧本拍的容量上限（手），不保证有回报。 -/
structure Report extends Observation where
  sellCapacity : ℕ
  buyCapacity : ℕ
  deriving DecidableEq, Repr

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

def decision (p : Policy Report) (seen : List Report) (o : Report) : Decision :=
  readDecision Report.toObservation p seen o

def arm (d : Decision) : Phase → Phase
  | .watching => match d.newSell with
    | some q => .selling q
    | none => .watching
  | other => other

def sold (c : Config) (o : Report) (k : ℕ) : Leg := ⟨k*c.lotA, o.px.a, c.feeA⟩
def bought (c : Config) (o : Report) (l : ℕ) : Leg := ⟨l*c.lotB, o.px.b, c.feeB⟩

def sell (c : Config) (h : Book) (t : Tick) : Phase → Phase
  | .selling q =>
    let k := t.ack.soldLots
    let s := sold c t.report k
    if 0 < c.lotA ∧ 0 < t.report.px.a ∧ 0 < k ∧ k ≤ q ∧ k ≤ t.report.sellCapacity ∧
        (s.units : ℤ) ≤ h.a ∧ 0 ≤ (sellBook h s).cash then .funded s else .selling q
  | other => other

def buy (c : Config) (h : Book) (enter : Bool) (t : Tick) : Phase → Phase
  | .funded s =>
    let l := t.ack.boughtLots
    let b := bought c t.report l
    if enter ∧ 0 < c.lotB ∧ 0 < t.report.px.b ∧
        0 < l ∧ l ≤ t.report.buyCapacity ∧ gross b ≤ gross s ∧
        0 ≤ (buyBook (sellBook h s) b).cash then .settled s b else .funded s
  | other => other

/-- received 是收到的手数（可能被拒）；已接纳的成交股数、成交价和费用只看 state.phase。 -/
structure Reading where
  decision : Decision
  received : Ack
  state : State
  balance : Book
  deriving DecidableEq, Repr

/-- 单拍公共入口。先由已公开的历史与本拍报告决定授权，再验实际卖回报、买回报，
最后由已生效的腿得到现金和两股持仓。返回的 state 可以直接续接下一拍。 -/
def readTick (c : Config) (initial : Book) (p : Policy Report) (st : State) (t : Tick) : Reading :=
  let d := decision p st.seen t.report
  let sale := sell c initial t (arm d st.phase)
  let ph := buy c initial d.enter t sale
  ⟨d, t.ack, ⟨st.seen ++ [t.report], ph⟩, account initial ph⟩

def step (c : Config) (h : Book) (p : Policy Report) (st : State) (t : Tick) : State :=
  (readTick c h p st t).state

def run (c : Config) (initial : Book) (p : Policy Report) (xs : List Tick) : State :=
  xs.foldl (step c initial p) init

theorem resume (c : Config) (h : Book) (p : Policy Report) (pre xs : List Tick) :
    run c h p (pre ++ xs) = xs.foldl (step c h p) (run c h p pre) := by
  simp [run]

/-- 决策只能读公开报告；此前或本拍的回报可以改变账户，却不改变此前缀上的政策输入。 -/
theorem public_prefix (c : Config) (h : Book) (p : Policy Report) (xs : List Tick) (t : Tick) :
    (readTick c h p (run c h p xs) t).decision = decision p (xs.map Tick.report) t.report := by
  have seen (ts : List Tick) (st : State) :
      (ts.foldl (step c h p) st).seen = st.seen ++ ts.map Tick.report := by
    induction ts generalizing st with
    | nil => simp
    | cons a ts ih => simp [ih,step,readTick,List.append_assoc]
  change decision p (run c h p xs).seen t.report = _
  rw [run, seen]; rfl

def solvent (h : Book) : Prop := 0 ≤ h.cash ∧ 0 ≤ h.a ∧ 0 ≤ h.b

/-- 每个可见前缀都保持非负现金与双股非负持仓，包括错单、缺成交及卖成买未成。 -/
theorem solvent_run (c : Config) (h : Book) (p : Policy Report) (ts : List Tick) (capital : solvent h) :
    solvent (account h (run c h p ts).phase) := by
  have arm_safe (d : Decision) (initial : Book) (ph : Phase)
      (old : solvent (account initial ph)) : solvent (account initial (arm d ph)) := by
    cases ph <;> simp only [arm]
    · split <;> exact old
    all_goals exact old

  have sell_safe (c : Config) (h : Book) (t : Tick) (ph : Phase)
      (old : solvent (account h ph)) : solvent (account h (sell c h t ph)) := by
    cases ph with
    | watching | funded | settled => exact old
    | selling q =>
      simp only [sell]
      split_ifs with valid
      · rcases valid with ⟨_,_,_,_,_,available,money⟩
        exact ⟨money,sub_nonneg.mpr available,old.2.2⟩
      · exact old

  have buy_safe (c : Config) (h : Book) (enter : Bool)
      (t : Tick) (ph : Phase) (old : solvent (account h ph)) :
      solvent (account h (buy c h enter t ph)) := by
    cases ph with
    | watching | selling | settled => exact old
    | funded s =>
      simp only [buy]
      split_ifs with valid
      · rcases valid with ⟨_,_,_,_,_,_,money⟩
        exact ⟨money,old.2.1,add_nonneg old.2.2 (Int.natCast_nonneg _)⟩
      · exact old
  have every (xs : List Tick) (st : State) (valid : solvent (account h st.phase)) :
      solvent (account h (xs.foldl (step c h p) st).phase) := by
    induction xs generalizing st with
    | nil => exact valid
    | cons t xs ih =>
      apply ih
      exact buy_safe _ _ _ _ _ (sell_safe _ _ _ _ (arm_safe _ _ _ valid))
  exact every ts init capital

end

end ChanLab.Fin.ParitySwap
