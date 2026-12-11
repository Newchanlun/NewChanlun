import FundFills

namespace FundFills.Examples
open FundFills

/-- 同一市场的买卖整手可不同；测试用 5 元最低佣金或全零费。 -/
def venue (L : Nat) (h : 0 < L) (fee : Nat) : Venue :=
  ⟨L,1,h,by decide,fun _ _ => fee,fun _ _ _ => Nat.cast_nonneg _⟩

def std := venue 1 (by decide) 5
def odd := venue 100 (by decide) 0

/-- 预先固定的指令表。price 和 signal 已可见，depth 不在策略参数内。
signal=0 等；1 撤；2 反向（买限价1000/卖限价1）；其它值 n+2 委托开仓 n 股。 -/
def ticket : Policy := fun t _ signal =>
  match signal with
  | 0 => .wait
  | 1 => .cancel
  | 2 => .reverse (if t.state.first = .sell then 1000 else 1)
  | n + 3 => .start (n+1) (if t.state.first = .buy then 1000 else 1)

def rr (v : Venue) (b : Book) (side : Side) (xs : List Tick) : State :=
  (run v ticket ⟨beginRound b side, []⟩ xs).state

def single (v : Venue) (b : Book) (s : Side) (q : Nat) (p : ℚ) : Book :=
  (rr v b s [⟨p,q+2,q⟩]).book

def base := single std (fresh 1020) .buy 100 10
def opened100 := [Tick.mk 10 102 100]
def beforeSell := opened100 ++ [⟨10,1,0⟩]
def up := rr std base .buy (beforeSell ++ [⟨11,2,100⟩])
def down := rr std base .buy (beforeSell ++ [⟨4,2,100⟩])
def noDepth := rr std base .buy (beforeSell ++ [⟨11,2,0⟩])
def cancelled := rr std base .buy (beforeSell ++ [⟨4,2,100⟩,⟨4,1,100⟩])

/-- lot=100 的市场从零仓、无外部注资抵达 (现金 c，股票 150)。
先 200@10，再卖 150@10，再买 100@15，零费；卖最小单位=1。 -/
def base150 (c : Nat) :=
  single odd (single odd (single odd (fresh (2000+(c:ℚ))) .buy 200 10) .sell 150 10) .buy 100 15

def round150 (c : Nat) : State :=
  rr odd (base150 c) .sell [⟨11,152,150⟩,⟨10,2,150⟩]

def full100 := rr odd (base150 0) .sell [⟨11,102,100⟩,⟨10,2,100⟩]
def denied := rr odd (fresh 0) .sell [⟨11,152,150⟩]

def fragments := rr std base .sell [⟨11,4,1⟩,⟨11,0,1⟩,⟨10,2,2⟩]
def oneShot := rr std base .sell [⟨11,4,2⟩,⟨10,2,2⟩]

/-- 观测表：现金/持股/Cf/全账费用/本回合开腿与补腿/当前挂单余额。 -/
structure Row where
  cash : ℚ
  shares : Nat
  cf : ℚ
  fees : ℚ
  opened : Nat
  returned : Nat
  live : Option Nat
  deriving DecidableEq, Repr

def row (a : State) : Row := ⟨a.book.cash,a.book.shares,cf a.book,a.book.fees,
                              a.opened,a.returned,a.live.map Order.left⟩

-- 核验使用内核 decide/kernel reduction，不用 native_decide 或外部计算公理。
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

example : (base.cash,base.shares,cf base) = (15,100,1005) := by decide +kernel
example : row (rr std base .buy opened100) = ⟨0,101,1020,10,1,0,some 99⟩ := by decide +kernel
example : row up = ⟨6,100,1014,15,1,1,none⟩ := by decide +kernel
example : row down = ⟨0,101,1020,10,1,0,some 1⟩ := by decide +kernel
example : row noDepth = ⟨0,101,1020,10,1,0,some 1⟩ := by decide +kernel
example : row cancelled = ⟨0,101,1020,10,1,0,none⟩ := by decide +kernel
example : (cf base / base.principal, cf up.book / up.book.principal) =
           (67/68,169/170) := by decide +kernel
example : (100:ℚ)*(11-10) ≥ 5+5 := by decide +kernel
example : (1:ℚ)*(11-10) < 5+5 := by decide +kernel
example : ((base150 0).cash,(base150 0).shares,(base150 400).cash,(base150 400).shares) =
           (0,150,400,150) := by decide +kernel
example : row (round150 0) = ⟨650,100,1350,0,150,100,some 50⟩ := by decide +kernel
example : row (round150 400) = ⟨1050,100,1350,0,150,100,some 50⟩ := by decide +kernel
example : row full100 = ⟨100,150,1900,0,100,100,none⟩ := by decide +kernel
example : row denied = ⟨0,0,0,0,0,0,some 150⟩ := by decide +kernel
example : row fragments = ⟨2,100,1018,20,2,2,none⟩ := by decide +kernel
example : row oneShot = ⟨7,100,1013,15,2,2,none⟩ := by decide +kernel

-- 冻结稿把“最大可负担整手”再与 150 取 min，不保证结果还是整手。
example : (min 150 ((1650/10/100)*100),min 150 ((2050/10/100)*100)) =
            (100,(150 : Nat)) := by decide +kernel
example : ¬(100:Nat) ∣ 150 := by decide +kernel

#eval ("买腿截量",row (rr std base .buy opened100))
#eval ("11元卖出",row up)
#eval ("4元不成",row down)
#eval ("触价无量",row noDepth)
#eval ("撤单留腿",row cancelled)
#eval ("零余钱150股卖回",row (round150 0))
#eval ("400余钱150股卖回",row (round150 400))
#eval ("100股完整闭合",row full100)
#eval ("空仓获准",row denied)
#eval ("拆成交与整笔",row fragments,row oneShot)

end FundFills.Examples
