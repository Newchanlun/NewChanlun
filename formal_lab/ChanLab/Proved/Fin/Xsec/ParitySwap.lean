module

public import ChanLab.Proved.Fin.Xsec.ParitySwap.Exact
public import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # 比价换股：观察、两腿成交和原仓对照的单入口

导入本模块，用 readTick 在同一前缀分别取 decision、received、state.phase 与 balance。
advantage 用同一初仓和终价比较换股与继续持有。pnl 分开未成、只卖及双腿；只有两腿
实际毛额相等且各自成交价为正，才能用倍数差扣两费。若先卖后买，两个倍数各自以成交拍为起点。
-/

open ChanLab.Xsec.ParitySwap
namespace ChanLab.Fin.ParitySwap

@[expose] public section

def wealth (h : Book) (terminal : Quote) : ℚ :=
  (h.cash : ℚ) + (h.a : ℚ)*terminal.a + (h.b : ℚ)*terminal.b

def advantage (initial : Book) (p : Phase) (terminal : Quote) : ℚ :=
  wealth (account initial p) terminal - wealth initial terminal

/-- 同一资本、同一终值报价对持有的超额财富，覆盖尚未发单、未成、单腿和两腿。 -/
theorem pnl (h : Book) (p : Phase) (z : Quote) :
    advantage h p z =
    match p with
    | .watching | .selling _ => 0
    | .funded s => (s.units : ℚ)*(s.price - (z.a : ℚ)) - s.fee
    | .settled s b => (s.units : ℚ)*(s.price - (z.a : ℚ)) +
        (b.units : ℚ)*(z.b - (b.price : ℚ)) - s.fee - b.fee := by
  cases p <;> simp only [advantage, wealth, account, sellBook, buyBook, gross] <;>
    push_cast <;> ring

/-- 同毛额时，跨价收益倍数差乘以实转毛额，再减两笔真费用。 -/
theorem equal_value_return (h : Book) (s b : Leg) (z : Quote)
    (hs : 0 < s.price) (hb : 0 < b.price) (equal : gross s = gross b) :
    advantage h (.settled s b) z =
      (gross s : ℚ)*((z.b : ℚ)/b.price - (z.a : ℚ)/s.price) - s.fee - b.fee := by
  have ex : (s.units : ℚ)*s.price = (b.units : ℚ)*b.price := by exact_mod_cast equal
  have es : (s.price : ℚ) ≠ 0 := by positivity
  have eb : (b.price : ℚ) ≠ 0 := by positivity
  have legA : (s.units : ℚ)*s.price * ((z.a : ℚ)/s.price) = s.units*(z.a : ℚ) := by field_simp
  have legB : (s.units : ℚ)*s.price * ((z.b : ℚ)/b.price) = b.units*(z.b : ℚ) := by
    rw [ex]; field_simp
  rw [pnl]
  simp only [gross, Nat.cast_mul, mul_sub, legA, legB]
  linarith

theorem beats_hold_iff (h : Book) (s b : Leg) (z : Quote)
    (hs : 0 < s.price) (hb : 0 < b.price) (equal : gross s = gross b) :
    0 < advantage h (.settled s b) z ↔
      (s.fee : ℚ) + b.fee <
        (gross s : ℚ) * ((z.b : ℚ)/b.price - (z.a : ℚ)/s.price) := by
  rw [equal_value_return h s b z hs hb equal]
  constructor <;> intro a <;> linarith

end

end ChanLab.Fin.ParitySwap
