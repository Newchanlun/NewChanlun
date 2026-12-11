import RatioOnline.Exact
import RatioOnline.Wealth

namespace RatioOnline.Example
open RatioOnline
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

def cfg : Config := ⟨2,5,1,1⟩
def start : Book := ⟨2,10,0⟩
def report (q : Quote) (change : Bool) : Report :=
  ⟨q,200,100,true,change,5,5⟩
def watchPolicy : Policy :=
  ⟨fun past now => if gapMoved past now && gap now then 5 else 0, fun _ _ => true⟩
def initialTick : Tick := ⟨report ⟨12,25⟩ false,⟨0,0⟩⟩
def spot (cfm : Bool) (k l : ℕ) : Tick := ⟨report ⟨12,8⟩ cfm,⟨k,l⟩⟩
def later (q : Quote) : Tick := ⟨report q false,⟨0,0⟩⟩
def prefixTape := [initialTick,spot true 5 3]
def hi : Quote := ⟨12,10⟩
def lo : Quote := ⟨12,6⟩
def state (t : List Tick) := run cfg start watchPolicy t
def book (t : List Tick) := account start (state t).phase
def payoff (t : List Tick) (z : Quote) := advantage start (state t).phase z

/-- 观察确实有变化；出现倒挂但没有基本面迹象时，连卖单都不发。 -/
theorem no_auto : gapMoved [initialTick.report] (spot false 5 3).report = true ∧
    gap (spot false 5 3).report = true ∧
    (state [initialTick,spot false 5 3]).phase = .watching ∧
    (state [initialTick,spot true 0 0]).phase = .selling 5 ∧
    book [initialTick,spot true 0 0] = start := by decide +kernel

/-- 行业地位确认是该换股方案的硬门。只有观察政策自选“新倒挂”时，倒挂才是其额外条件。 -/
theorem no_inversion_needed :
    let o := report ⟨12,25⟩ true
    let rankOnly : Policy := ⟨fun _ _ => 5,fun _ _ => true⟩
    gap o = false ∧ arm rankOnly [initialTick.report] o .watching = .selling 5 ∧
      arm watchPolicy [initialTick.report] o .watching = .watching := by decide +kernel

/-- 三笔时钟复用相同观察和成交前缀；两个终点分别严格胜过、落后于原仓。 -/
theorem branches :
    book prefixTape = ⟨0,0,15⟩ ∧
    book (prefixTape ++ [later hi]) = ⟨0,0,15⟩ ∧
    book (prefixTape ++ [later lo]) = ⟨0,0,15⟩ ∧
    payoff (prefixTape ++ [later hi]) hi = 28 ∧
    payoff (prefixTape ++ [later lo]) lo = -32 := by decide +kernel

/-- 比较只许读共同前缀、在“按本策略换／不换”二者中择一的政策。
不存在这种选择同时取得两个终点的事后较优财富。 -/
theorem no_hindsight_choice (choose : List Report → Bool) :
    ¬ ((if choose (prefixTape.map Tick.report) then payoff (prefixTape ++ [later hi]) hi else 0) ≥
          max 0 (payoff (prefixTape ++ [later hi]) hi) ∧
       (if choose (prefixTape.map Tick.report) then payoff (prefixTape ++ [later lo]) lo else 0) ≥
          max 0 (payoff (prefixTape ++ [later lo]) lo)) := by
  rcases branches with ⟨_,_,_,up,down⟩
  cases e : choose (prefixTape.map Tick.report) <;> rw [up,down] <;> decide

/-- 同一卖成量：未买、部分买入、缺一单位费用，都不会被记为等额双腿。 -/
theorem real_fills :
    book [initialTick,spot true 5 0] = ⟨121,0,0⟩ ∧
    book [initialTick,spot true 5 2] = ⟨40,0,10⟩ ∧
    account ⟨1,10,0⟩ (run cfg ⟨1,10,0⟩ watchPolicy prefixTape).phase = ⟨120,0,0⟩ ∧
    payoff [initialTick,spot true 5 2] hi = 18 := by decide +kernel

def delayed : Policy := {watchPolicy with enter := fun _ o => decide (o.px.b ≤ 6)}
def delayedPrefix := [initialTick,spot true 5 0]
def buyLater : Tick := ⟨report lo false,⟨0,4⟩⟩
theorem distinct_execution_times :
    account start (run cfg start delayed delayedPrefix).phase = ⟨121,0,0⟩ ∧
    account start (run cfg start delayed (delayedPrefix ++ [buyLater])).phase = ⟨0,0,20⟩ ∧
    advantage start (run cfg start delayed (delayedPrefix ++ [buyLater,later hi])).phase hi = 78 := by decide +kernel

theorem ticket_values : Nat.lcm (2*12) (5*8) = 120 ∧
    ¬ (Nat.lcm (2*12) (5*8) ∣ 80) ∧ (200*12 : ℕ) ≠ 100*8 := by decide +kernel

#eval (state [initialTick,spot false 5 3]).phase
#eval (state [initialTick,spot true 0 0]).phase
#eval (state prefixTape).phase
#eval book prefixTape
#eval (wealth start hi,wealth (book prefixTape) hi,wealth start lo,wealth (book prefixTape) lo)
#eval book [initialTick,spot true 5 2]
#eval (run cfg start delayed (delayedPrefix ++ [buyLater])).phase
#print axioms prefix_causal
#print axioms solvent_run
#print axioms exact_possible
#print axioms pnl
#print axioms beats_hold_iff
#print axioms no_hindsight_choice

end RatioOnline.Example
