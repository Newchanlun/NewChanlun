import Full.Signal
namespace Cap
open X46
inductive Mode | fractional | lotMax (size : Nat) | lotExact (size : Nat) deriving Repr, DecidableEq

def proposal (mode : Mode) (cash ask : Rat) : Option Rat :=
  match mode with
  | .fractional => some (cash/ask)
  | .lotMax s | .lotExact s => do
    guard (s > 0)
    let q : Rat := ((cash/(ask*s)).floor.toNat : Rat)*s
    if mode == .lotExact s then guard (q*ask == cash)
    return q

/-- 所有模式共用同一成交门，不成交零股，不用盘口上限代替现金门。 -/
def size (mode : Mode) (cash ask cap : Rat) : Option Rat := do
  guard (0 < ask && 0 < cash)
  let q ← proposal mode cash ask
  guard (0 < q && q ≤ cap && q*ask ≤ cash)
  return q

inductive Exit | book | lowerOrBook deriving Repr, DecidableEq
structure Plan where
  entryMode : Mode
  ex : Exit
  allowA : Bool
  initial : Rat
  deriving Repr

structure Position where
  name : Name
  n : Nat
  ask : Rat
  q : Rat
  rest : Rat
  old : Key
  lower : Option Tag
structure Fill where
  name : Name
  n0 : Nat
  n1 : Nat
  ask : Rat
  bid : Rat
  q : Rat
  rest : Rat
  byLower : Bool
  byNew : Bool
  deriving Repr
structure Book where
  -- 每个系统各自保存现金与持有，反事实不共用成交记录。
  cash : Rat
  held : Option Position := none
  done : List Fill := []

structure Tick where
  n : Nat
  af : Fx
  bf : Fx
  pa : Rat
  pb : Rat
  capacity : Rat
  firstA : Bool
  firstB : Bool

def Tick.get (f : Tick) (nm : Name) := match nm with
  | .A => (f.af,f.pa,f.firstA)
  | .B => (f.bf,f.pb,f.firstB)

def buy (p : Plan) (acc : Book) (f : Tick) (nm : Name) : Option Book := do
  let (fx,px,fst) := f.get nm
  guard (fst && fx.rd.third && fx.rd.newCenter.isNone && acc.held.isNone)
  let old ← fx.rd.old
  let q ← size p.entryMode acc.cash px f.capacity
  let rest := acc.cash-q*px
  return {acc with cash:=rest, held:=some ⟨nm,f.n,px,q,rest,old,anchor fx⟩}

def step (p : Plan) (acc : Book) (f : Tick) : Book :=
  match acc.held with
  | none =>
    let first := if p.allowA then buy p acc f .A else none
    (first <|> buy p acc f .B).getD acc
  | some pos =>
    let (fx,px,_) := f.get pos.name
    let n := fx.rd.newCenter.isSome
    let a := p.ex == .lowerOrBook && lowerFail fx pos.lower
    if f.n > pos.n && fx.rd.old == some pos.old && (a || n) &&
       0 < px && pos.q ≤ f.capacity then
      ⟨acc.cash + pos.q*px,none,acc.done++[⟨pos.name,pos.n,f.n,pos.ask,px,pos.q,pos.rest,a,n⟩]⟩
    else acc

def occupied (f : List Fill) : Nat := (f.map (fun t => t.n1-t.n0)).sum
def pnl (f : List Fill) : Rat := (f.map (fun t => t.q*(t.bid-t.ask))).sum
def moneyRate (f : List Fill) : Option Rat := if occupied f > 0 then some (pnl f/occupied f) else none
def priceRate (f : List Fill) : Option Rat := if occupied f > 0 then
  some ((f.map (fun t => t.bid/t.ask-1)).sum/occupied f) else none

end Cap
