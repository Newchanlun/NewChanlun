import Screen
import Priority
namespace Joint
open FundFills
structure Pair (α : Type) where
  fast : α
  slow : α
  deriving DecidableEq,Repr

def venue : Venue := ⟨1,1,by decide,by decide,fun _ _=>0,by intros; rfl⟩
abbrev Depth := Side → Nat
def cap (buy sell : Nat) : Depth | .buy => buy | .sell => sell
def available (a : State) (d : Depth) := a.live.elim 0 (fun o=>d o.side)
def unused (p : ℚ) (a : State) (d : Depth) : Depth :=
  match a.live with
  | none => d
  | some o => StockVoices.debit d o.side (fill venue a.book o p (d o.side))
-- 一只证券、外部两侧盘口；快重先成交，其实成量才扣减该侧。
def matchBook (p : ℚ) (d : Depth) (x : Pair State) : Pair State :=
  ⟨settle venue x.fast p (available x.fast d),
   settle venue x.slow p (available x.slow (unused p x.fast d))⟩
def ticket (b : Book) (s : Side) (p : ℚ) : State := command (beginRound b s) (.start 1 p)
def seed (c p : ℚ) : Pair Book :=
  let y:=matchBook p (cap 2 0) ⟨ticket (fresh 250) .buy p,ticket (fresh (100+c)) .buy p⟩
  ⟨y.fast.book,y.slow.book⟩

inductive Move | addFast | trimFast | stay deriving DecidableEq,Repr
def orders (m : Move) (x : Pair Book) (p : ℚ) : Pair State := match m with
  | .addFast => ⟨ticket x.fast .buy p,ticket x.slow .sell p⟩
  | .trimFast => ⟨ticket x.fast .sell p,ticket x.slow .buy p⟩
  | .stay => ⟨beginRound x.fast .buy,beginRound x.slow .sell⟩
def entry (m : Move) (x : Pair Book) (p : ℚ) : Pair State :=
  matchBook p (cap 1 1) (orders m x p)
def unwind (s : Pair State) (p : ℚ) : Pair State :=
  matchBook p (cap 1 1) ⟨command s.fast (.reverse p),command s.slow (.reverse p)⟩

structure Held where
  stock : Stock
  state : Pair State
  deriving DecidableEq,Repr
abbrev Rule := History → Pair Book → Move
def fixed (m : Move) : Rule := fun _ _=>m
-- 原仓为 s 的账户不能拿另一股的许可或价格。实验只接受唯一地址。
def enter (π : Rule) (h : History) (s : Stock) (b : Pair Book) : Option Held := do
  if paths h != [s] then none else
    let p ← (h (.single s)).getLast?
    return ⟨s,entry (π h b) b p⟩
-- 已承诺的回补/卖回只在原先具名标的上操作。
def follow (h : History) (old : Held) : Option Held := do
  let p ← (h (.single old.stock)).getLast?
  return ⟨old.stock,unwind old.state p⟩

theorem lastQuote (z : Bool) (n : Node) (j : Nat) :
    (history z (j+1) n).getLast?=some (tape z n j) := by
  unfold history Chan.Defs.Limits.prefixOf
  rw [List.ofFn_succ'];simp

def initial (z : Bool) (c : ℚ) := seed c (tape z (.single .a) 0)
def openedAt (π : Rule) (z : Bool) (c : ℚ) :=
  enter π (history z 1104) .a (initial z c)
def finalAt (π : Rule) (z : Bool) (c : ℚ) :=
  (openedAt π z c).bind (follow (history z 1105))
def chosen (π : Rule) (c : ℚ) := π (history false 1104) (seed c 100)
def forkPrice (z : Bool) : ℚ := if z then 145 else 139
theorem earlyReject (π : Rule) (z : Bool) (c : ℚ) :
    enter π (history z 1103) .a (initial z c)=none := by simp [enter,noPath]
theorem firstActual (π : Rule) (z : Bool) (c : ℚ) : openedAt π z c=
    some ⟨.a,entry (chosen π c) (seed c 100) 142⟩ := by
  simp only [openedAt,enter,onlyPath,bne_self_eq_false, Bool.false_eq_true,ite_false,
    lastQuote z _ 1103,quote1,initial,quote0]
  cases z
  · rfl
  · rw [sameHistory 1104 (by decide)];rfl
theorem finalActual (π : Rule) (z : Bool) (c : ℚ) : finalAt π z c=
    some ⟨.a,unwind (entry (chosen π c) (seed c 100) 142) (forkPrice z)⟩ := by
  simp [finalAt,firstActual,follow,lastQuote z _ 1104,quote2,forkPrice]

-- 不论后续如何报价，两本账均分别保持现金与股数恒等式；撤挂不创造钱股。
theorem matchValid (x : Pair State) (p : ℚ) (d : Depth) (hf : Valid x.fast.book) (hs : Valid x.slow.book) :
    Valid (matchBook p d x).fast.book ∧ Valid (matchBook p d x).slow.book := by
  have go (a : State) (n : Nat) (h : Valid a.book) : Valid (settle venue a p n).book := by
    unfold settle
    split
    · exact h
    · exact post_valid h (fill_legal ..)
  exact ⟨go _ _ hf,go _ _ hs⟩
theorem nextValid (x : Pair State) (p : ℚ) (hf : Valid x.fast.book) (hs : Valid x.slow.book) :
    Valid (unwind x p).fast.book ∧ Valid (unwind x p).slow.book :=
  matchValid _ _ _ (by simpa using hf) (by simpa using hs)

-- 观测包含未完成的原生限价委托，不能把零成交误记为复位。
abbrev Row := ℚ × Nat × Nat × Nat × Option Order
local instance rowEq : DecidableEq Row := inferInstanceAs (DecidableEq (ℚ × Nat × Nat × Nat × Option Order))
def row (s : State) : Row := (s.book.cash,s.book.shares,s.opened,s.returned,s.live)
def rows (h : Held) : Row × Row := (row h.state.fast,row h.state.slow)
theorem seedRead : ((seed 142 100).fast.cash,(seed 142 100).fast.shares,
    (seed 142 100).slow.cash,(seed 142 100).slow.shares)=(150,1,142,1) := by decide +kernel
theorem openRead (z : Bool) :
    (openedAt (fixed .addFast) z 142).map rows=some ((8,2,1,0,none),(284,0,1,0,none)) := by
  rw [firstActual];decide +kernel
theorem closeRead (z : Bool) :
    (finalAt (fixed .addFast) z 142).map rows =
    some ((if z then 153 else 147,1,1,1,none),(if z then 139 else 145,1,1,1,none)) := by
  rw [finalActual];cases z <;> decide +kernel
theorem shortCash : (finalAt (fixed .addFast) true 2).map rows =
    some ((153,1,1,1,none),(144,0,1,0,some ⟨.buy,1,145⟩)) := by
  rw [finalActual];decide +kernel
theorem exactCash (z : Bool) : (finalAt (fixed .addFast) z 3).map rows =
    some ((if z then 153 else 147,1,1,1,none),(if z then 0 else 6,1,1,1,none)) := by
  rw [finalActual];cases z <;> decide +kernel

#print axioms firstActual
#print axioms finalActual
#print axioms closeRead
#print axioms shortCash
end Joint
