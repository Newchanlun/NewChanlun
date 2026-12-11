import License
namespace Switch
open Joint FundFills
inductive Job | oldPair (authorizedAt : Nat) | sellOld (permit : Permit) | buyNew (permit : Permit)
  deriving DecidableEq,Repr
structure Slice where
  name : Stock
  job : Job
  submittedAt : Nat
  state : State
  deriving DecidableEq,Repr
structure Lane where
  now : Slice
  pending : Option Permit := none
  past : List Slice := []
  deriving DecidableEq,Repr

-- 入账合同：只有刚发行的许可可入队；同重不覆盖早先未完换股。
def accept (q : Nat) (p : Option Permit) (v : Lane) : Lane :=
  match p,v.pending with
  | some r,none =>
    if r.seen=q ∧ r.src=v.now.name ∧ r.src≠r.dst then {v with pending:=some r} else v
  | _,_=>v
def request (old : Stock) (h : History) (external : Bool) : Option Permit :=
  if external then mandate old h else none

-- 已回旧配对欠腿，或曾实买新股：卖出必须交付本证券真实的一股。
def ready (x : Slice) : Bool :=
  x.state.live.isNone && x.state.book.shares==1 &&
  match x.job with
  | .oldPair _ => decide (0<x.state.opened ∧ x.state.returned=x.state.opened)
  | .buyNew _ => x.state.opened==1
  | .sellOld _ => false

-- 同重移资，旧账钱转出，只将这笔钱作为新证券账的本金；旧账仍归原证券。
def swept (b : Book) : Book := {b with cash:=0,withdrawn:=b.withdrawn+b.cash}
def canSweep (x : Slice) : Bool :=
  x.state.book.shares==0 && x.state.live.isNone && x.state.opened==1

abbrev Quotes := Stock → ℚ
abbrev Liquidity := Stock → Side → Nat
def prepare (q : Nat) (price : Quotes) (v : Lane) : Lane :=
  match v.pending with
  | none=>v
  | some r=>
    if r.src≠v.now.name ∨ r.dst=r.src ∨ q≤r.seen then v else
    match v.now.job with
    | .sellOld a =>
      if a=r && canSweep v.now then
        let b:=v.now.state.book
        let archive:Slice:={v.now with state:={v.now.state with book:=swept b}}
        ⟨⟨r.dst,.buyNew r,q,ticket (fresh b.cash) .buy (price r.dst)⟩,none,archive::v.past⟩
      else v
    | _ =>
      if ready v.now then
        ⟨⟨r.src,.sellOld r,q,ticket v.now.state.book .sell (price r.src)⟩,some r,v.now::v.past⟩
      else v

def hit (p : Quotes) (d : Liquidity) (v : Lane) := match v.now.state.live with
  | none=>0
  | some o=>fill venue v.now.state.book o (p v.now.name) (d v.now.name o.side)
def consume (p : Quotes) (d : Liquidity) (v : Lane) : Liquidity := fun s side =>
  match v.now.state.live with
  | none=>d s side
  | some o=>if s=v.now.name ∧ side=o.side then d s side-hit p d v else d s side

def execute (p : Quotes) (d : Liquidity) (v : Lane) : Lane :=
  let x:=v.now
  {v with now:={x with state:=settle venue x.state (p x.name) (available x.state (d x.name))}}
def step (q : Nat) (p : Quotes) (d : Liquidity) (vs : Pair Lane) : Pair Lane :=
  let f:=prepare q p vs.fast
  let l:=prepare q p vs.slow
  ⟨execute p d f,execute p (consume p d f) l⟩

-- 原股未平的 reverse 作为原生挂单服务；新地址既不撤单，也不换它的证券名、限价或来源。
theorem preserveLive (q : Nat) (p : Quotes) (v : Lane) (o : Order) (h : v.now.state.live=some o) :
    prepare q p v=v := by
  cases hp:v.pending with
  | none=>simp [prepare,hp]
  | some permit=>cases j:v.now.job <;> simp [prepare,hp,j,ready,canSweep,h]
theorem separate (p : Quotes) (d : Liquidity) (v : Lane) (s : Stock) (side : Side) (ne : s≠v.now.name) :
    consume p d v s side=d s side := by cases h:v.now.state.live <;> simp [consume,h,ne]
theorem capUsed (p : Quotes) (d : Liquidity) (v : Lane) (o : Order) (h : v.now.state.live=some o) :
    consume p d v v.now.name o.side+hit p d v=d v.now.name o.side := by
  have le:=le_trans (fill_le venue v.now.state.book o (p v.now.name) (d v.now.name o.side)) (min_le_right ..)
  simp [consume,hit,h];omega

theorem sweepValid (b : Book) (h : Valid b) : Valid (swept b) ∧ Valid (fresh b.cash) ∧
    (swept b).cash+(fresh b.cash).cash=b.cash := by
  obtain ⟨hn,eq,sh⟩:=h
  refine ⟨⟨le_rfl,?_,sh⟩,fresh_valid hn,by simp [swept,fresh]⟩
  change 0+cf b+(b.withdrawn+b.cash)=b.principal;linarith
theorem noRelabel (q : Nat) (p : Quotes) (v : Lane)
    (different : (prepare q p v).now.name≠v.now.name) :
    ∃ r, v.pending=some r ∧ v.now.job=.sellOld r ∧ canSweep v.now=true ∧
      (prepare q p v).now.name=r.dst ∧ (prepare q p v).now.state.book.shares=0 ∧
      (prepare q p v).now.state.book.cash=v.now.state.book.cash := by
  cases h:v.pending with
  | none=>simp [prepare,h] at different
  | some r=>
    by_cases ok : r.src≠v.now.name ∨ r.dst=r.src ∨ q≤r.seen
    · simp [prepare,h,ok] at different
    have src : r.src=v.now.name := by by_contra n;exact ok (Or.inl n)
    cases j:v.now.job with
    | sellOld a=>
      by_cases done' : a=r ∧ canSweep v.now=true
      · obtain ⟨rfl,done'⟩:=done';exact ⟨a,rfl,rfl,done',by simp [prepare,h,ok,j,done'],by simp [prepare,h,ok,j,done',ticket,command,beginRound,fresh],by simp [prepare,h,ok,j,done',ticket,command,beginRound,fresh]⟩
      · simp [prepare,h,ok,j,done'] at different
    | oldPair t=> cases rr:ready v.now <;> simp only [prepare,h,ite_eq_right ok,j,rr] at different <;> simp_all
    | buyNew a=> cases rr:ready v.now <;> simp only [prepare,h,ite_eq_right ok,j,rr] at different <;> simp_all

#print axioms preserveLive
#print axioms noRelabel
#print axioms sweepValid
#print axioms capUsed
end Switch
