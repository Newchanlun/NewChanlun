import SepClock
import QuoteCash
namespace SepClock
open TO43

/-- 每次更新最多下移 d；上移不限。这是附加市场约束，不是中枢定义。 -/
def budget (d a : Int) : List Int → Bool
  | [] => true
  | q::qs => decide (a-d ≤ q) && budget d q qs
def lastPrice : Int → List Int → Int
  | a, [] => a
  | _, q::qs => lastPrice q qs

theorem after_updates (d : Int) (xs : List Int) (a : Int) (h : budget d a xs = true) :
    a - (xs.length:Int)*d ≤ lastPrice a xs := by
  induction xs generalizing a with
  | nil => simp [lastPrice]
  | cons q qs ih =>
    have hs : a-d ≤ q ∧ budget d q qs = true := by simpa [budget] using h
    have tail := ih q hs.2
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,lastPrice]
    linarith only [hs.1,tail]

theorem tail_floor (g d a : Int) (xs : List Int) (h : budget d a xs = true)
    (cover : (xs.length:Int)*d ≤ a-g) : g ≤ lastPrice a xs := by
  have low := after_updates d xs a h
  linarith

/-- 相邻两根原K仍有交点；这比买价列不跳穿 GG 多检查了原始区间。 -/
def connected (p : Chan.Defs.Order.Bar Int) : H → Bool
  | [] => true
  | q::qs => decide (q.lo ≤ p.hi ∧ p.lo ≤ q.hi) && connected q qs

def origTail : List Int := ((tape.drop 1939).take 13).map (·.lo)
set_option maxRecDepth 80000
set_option maxHeartbeats 4000000
theorem source_and_budget : (tape[1938]?.map (·.lo)) = some 25000 ∧ origTail.length = 13 ∧
    budget 189 25000 origTail = true ∧ budget 188 25000 origTail = false ∧
    lastPrice 25000 origTail = 26386 := by decide +kernel

theorem bridge_prices_and_ranges :
    (tape[1950]?.map (·.lo)) = some 26470 ∧
    connected (pt 26470) (shelf ++ [lowerBar]) = true ∧
    connected (pt 26470) (shelf ++ [upperBar]) = true ∧
    budget 249 26470 ((shelf ++ [lowerBar]).map (·.lo)) = true ∧
    budget 249 26470 ((shelf ++ [upperBar]).map (·.lo)) = true := by decide +kernel

theorem cash_at_discovery :
    NewExit.payment (market upperBar) 1982 0 = some ⟨19249,1,57097,19249,0,2903⟩ ∧
    NewExit.payment (market lowerBar) 1982 0 = some ⟨18751,1,56599,18751,0,3401⟩ ∧
    NewExit.payment stem 1981 19000 = some ⟨19000,1,56848,19000,0,3152⟩ := by decide +kernel

end SepClock
