import Mathlib.Tactic

namespace SkipReplay
structure Entry where
  symbol : ℕ
  time : ℕ
  price : ℕ
  fee : ℕ
  depth : ℕ  -- 本单可成交的股数，策略不读取
  ticket : ℕ -- 该信号的固定手数，一手一股
  allowed : Bool
  deriving Repr, DecidableEq
structure Exit where
  time : ℕ
  price : ℕ
  fee : ℕ
  depth : ℕ
  allowed : Bool
  deriving Repr, DecidableEq
structure Slot where
  enter : Entry
  leave : Exit
  deriving Repr, DecidableEq

/-- 策略只拿到已公开的入场信息、当下现金；不能读成交分配量或未来离场价。 -/
structure Seen where
  symbol : ℕ
  time : ℕ
  price : ℕ
  fee : ℕ
  ticket : ℕ
  allowed : Bool
  deriving DecidableEq, Repr

def Entry.seen (e : Entry) : Seen := ⟨e.symbol,e.time,e.price,e.fee,e.ticket,e.allowed⟩
abbrev Policy := Seen → ℤ → ℕ
def fixed : Policy := fun o _ => o.ticket
def full : Policy := fun o c => (c - o.fee).toNat / o.price

structure Position where
  atEntry : Entry
  shares : ℕ
  deriving DecidableEq, Repr
structure Wallet where
  cash : ℤ
  position : Option Position := none
  deriving DecidableEq, Repr
def flat (c : ℤ) : Wallet := ⟨c,none⟩

structure Fill where
  terms : Slot
  shares : ℕ
  deriving DecidableEq, Repr

def cost (e : Entry) (q : ℕ) : ℤ := ↑(q*e.price) + e.fee
def proceeds (x : Exit) (q : ℕ) : ℤ := ↑(q*x.price) - x.fee
def net (t : Slot) (q : ℕ) : ℤ := proceeds t.leave q - cost t.enter q
def duration (t : Slot) : ℕ := t.leave.time - t.enter.time

inductive Mark where
  | pass | busy | miss | boughtOnly (q : ℕ) | closed (f : Fill)
  deriving DecidableEq, Repr
abbrev Ticket := Bool × Slot  -- 开盘时是否使用该槽的政策；与成交成功次数无关。

def buyOK (e : Entry) (q : ℕ) : Prop :=
  e.allowed = true ∧ 0 < e.price ∧ 0 < q ∧ q ≤ e.depth
instance (e : Entry) (q : ℕ) : Decidable (buyOK e q) := by unfold buyOK; infer_instance
def sellOK (t : Slot) (q : ℕ) : Prop :=
  t.leave.allowed = true ∧ 0 < t.leave.price ∧ t.enter.time < t.leave.time ∧ q ≤ t.leave.depth
instance (t : Slot) (q : ℕ) : Decidable (sellOK t q) := by unfold sellOK; infer_instance

/-- 一手一股，逐腿全部成交或不成。允许现金暂闲；单持有，不借钱。 -/
def enterNow (π : Policy) (use : Bool) (e : Entry) (w : Wallet) : Wallet × Mark :=
  if !use then (w,.pass) else
  if w.position.isSome then (w,.busy) else
  let q := π e.seen w.cash
  if buyOK e q ∧ cost e q ≤ w.cash then
    (⟨w.cash - cost e q,some ⟨e,q⟩⟩,.boughtOnly q)
  else (w,.miss)

def closeNow (t : Slot) (v : Wallet × Mark) : Wallet × Mark :=
  match v.2 with
  | .boughtOnly q =>
    if sellOK t q ∧ 0 ≤ v.1.cash + proceeds t.leave q then
      (flat (v.1.cash + proceeds t.leave q),.closed ⟨t,q⟩)
    else v
  | _ => v

def step (π : Policy) (w : Wallet) (x : Ticket) : Wallet × Mark :=
  closeNow x.2 (enterNow π x.1 x.2.enter w)

def run (π : Policy) (w : Wallet) : List Ticket → Wallet × List Mark
  | [] => (w,[])
  | x::xs =>
    let v := step π w x
    let r := run π v.1 xs
    (r.1,v.2::r.2)

def all (xs : List Slot) : List Ticket := xs.map (fun x => (true,x))

/-- 从零编号：预先固定跳过第 k 个机会；后续市场机会不重新编号。 -/
def skipAt : ℕ → List Slot → List Ticket
  | _, [] => []
  | 0, t::ts => (false,t)::all ts
  | k+1,t::ts => (true,t)::skipAt k ts

theorem omit_at (p s : List Slot) (x : Slot) :
    skipAt p.length (p ++ x::s) = all p ++ (false,x)::all s := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    change (true,t) :: skipAt ts.length (ts ++ x::s) = (true,t) :: (all ts ++ (false,x)::all s)
    rw [ih]

theorem run_append (π : Policy) (w : Wallet) (a b : List Ticket) :
    run π w (a ++ b) =
      let v := run π w a
      let r := run π v.1 b
      (r.1,v.2 ++ r.2) := by
  induction a generalizing w with
  | nil => simp [run]
  | cons x xs ih => simp [run,ih]

/-- 保留原时钟；每次正时长，且下一次入场不早于前次离场。 -/
def orderedFrom (lower : ℕ) : List Slot → Prop
  | [] => True
  | s::ss => lower ≤ s.enter.time ∧ s.enter.time < s.leave.time ∧ orderedFrom s.leave.time ss

def closedRows (ms : List Mark) : List Fill := ms.filterMap fun
  | .closed f => some f
  | _ => none

end SkipReplay
