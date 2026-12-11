import X46.Stream
namespace X46
open Chan.Exec Chan.Defs.Order
inductive Name | A | B deriving DecidableEq,Repr
structure Fill where
  name : Name
  opened : Nat
  closed : Nat
  ask : Int
  bid : Int
  oldKey : Key
  newKey : Key
  deriving Repr
structure Hold where
  name : Name
  n : Nat
  ask : Int
  key : Key
structure Acct where
  cash : Int := 100000
  held : Option Hold := none
  fills : List Fill := []
structure Snap where
  n : Nat
  pxA : Int
  pxB : Int
  rdA : Reading
  rdB : Reading
  -- 观测结束后同价给一股：外生的即时可成交量，而非从 bar 推出。
  sizeA : Nat
  sizeB : Nat

def Snap.stock (f : Snap) (name : Name) : Reading × Int × Nat :=
  match name with | .A => (f.rdA,f.pxA,f.sizeA) | .B => (f.rdB,f.pxB,f.sizeB)

def enterOne (f : Snap) (account : Acct) (name : Name) : Option Acct := do
  let (rd,ask,depth) := f.stock name
  let old ← rd.old
  guard (rd.third && rd.newCenter.isNone)
  guard (0 < ask && ask ≤ account.cash && 0 < depth)
  guard (!account.fills.any (fun done => done.name == name))
  return {account with cash := account.cash-ask, held := some ⟨name,f.n,ask,old⟩}

def trade (allowA : Bool) (account : Acct) (f : Snap) : Acct :=
  match account.held with
  | some h =>
    let (rd,p,depth) := f.stock h.name
    match rd.newCenter with
    | some z =>
      if 0 < p && 0 < depth && rd.old == some h.key && h.n < f.n then
        {cash := account.cash+p, held := none,
         fills := account.fills ++ [⟨h.name,h.n,f.n,h.ask,p,h.key,z⟩]}
      else account
    | none => account
  | none =>
    let first := if allowA then enterOne f account .A else none
    (first <|> enterOne f account .B).getD account

def totalReturn (a : Acct) : Option Rat :=
  let d := (a.fills.map (fun f => f.closed-f.opened)).sum
  if d > 0 then some ((a.fills.map (fun f => (f.bid : Rat)/f.ask-1)).sum/d) else none

def totalMoney (a : Acct) : Option Rat :=
  let d := (a.fills.map (fun f => f.closed-f.opened)).sum
  if d > 0 then some ((((a.fills.map (fun f => f.bid-f.ask)).sum : Int) : Rat)/d) else none

structure Input where
  a : Bar Int
  b : Bar Int
  qtyA : Nat := 1
  qtyB : Nat := 1

structure Engine where
  sA : M.State := M.init
  sB : M.State := M.init
  n : Nat := 0
  both : Acct := {}
  onlyB : Acct := {}
  otherBook : Acct := {}

/-- 对报价流的左折叠。交易代码只看本拍刚生成的账本；绝不把最终塔传给过去。 -/
def advance (s : Engine) (x : Input) : Engine × Snap × Snap :=
  let u := appendQ s.sA x.a
  let v := appendQ s.sB x.b
  let a := current u
  let b := current v
  let f : Snap := ⟨s.n+1,x.a.lo,x.b.lo,a.1,b.1,x.qtyA,x.qtyB⟩
  let late : Snap := {f with rdA := a.2, rdB := b.2}
  (⟨u,v,s.n+1,trade true s.both f,trade false s.onlyB f,trade true s.otherBook late⟩,f,late)

def next (s : Engine) (x : Input) := (advance s x).1

def execute (input : List Input) : Engine := input.foldl next {}
theorem resume (h tail : List Input) : execute (h++tail) = tail.foldl next (execute h) := by
  simp [execute]
theorem causal (h t u : List Input) :
    execute ((h++t).take h.length) = execute ((h++u).take h.length) := by simp

def tape : List Input := (a.zip b).map (fun (x,y) => ⟨x,y,1,1⟩)
end X46
