import FundFills
namespace FundR3
open FundFills

/-- 旧价格策略的显式嵌入；当前价在尾端，忽略账、深度与信号。 -/
def pricePolicy (choose : List ℚ → Command) : Policy :=
  fun t p _ => choose ((t.seen.reverse.map Tick.price) ++ [p])

theorem price_projection {a b : Tape} (choose : List ℚ → Command) (p : ℚ) (s₁ s₂ : Nat)
    (h : a.seen.reverse.map Tick.price = b.seen.reverse.map Tick.price) :
    pricePolicy choose a p s₁ = pricePolicy choose b p s₂ := by simp [pricePolicy,h]

/-- 串行换回合只从无挂单、无旧欠腿账起局，历史行情不清空。这不是成交事件。 -/
def nextRound? (t : Tape) (s : Side) : Option Tape :=
  if t.state.live = none ∧ t.state.returned = t.state.opened
  then some ⟨beginRound t.state.book s,t.seen⟩ else none

theorem rollover_blocked {t : Tape} (s : Side) (h : t.state.returned < t.state.opened) :
    nextRound? t s = none := by simp [nextRound?,Nat.ne_of_lt h]
theorem rollover_exact {t : Tape} (s : Side) :
    nextRound? t s = some ⟨beginRound t.state.book s,t.seen⟩ ↔
    t.state.live = none ∧ t.state.returned = t.state.opened := by
  unfold nextRound?; split <;> simp_all
theorem retirement {t : Tape}
    (h : t.state.returned = t.state.opened) : t.state.opened = 0 ∨ closed t.state := by
  rcases Nat.eq_zero_or_pos t.state.opened with h0|hp
  · exact .inl h0
  · exact .inr ⟨hp,h⟩

/-- 有限带收尾被保留；cut 是预定/公开日志决定的非降观测索引，超尾取实际末账。 -/
def bookAt (v : Venue) (π : Policy) (t : Tape) (xs : List Tick) (k : Nat) : Book :=
  (run v π t (xs.take k)).state.book
theorem observed_g3 (v : Venue) (π : Policy) (t : Tape) (xs : List Tick)
    (cut : Nat → Nat) :
    let B := fun i => bookAt v π t xs (cut i)
    Antitone (fun i => cf (B i)) ↔
      ∀ i, spend (B i) (B (i+1)) + feesPaid (B i) (B (i+1)) ≤ proceeds (B i) (B (i+1)) :=
  path_g3 _

/-- 从真实未补齐前缀出发；零深度是本样本空间内的允许延拓。 -/
theorem misses_every_deadline {v π t} (hd : t.state.returned < t.state.opened)
    (T : Nat) (p : ℚ) (s : Nat) :
    ∃ xs : List Tick, xs.length = T ∧ ¬closed (run v π t xs).state := by
  refine ⟨List.replicate T ⟨p,s,0⟩, by simp, no_unconditional_close hd _ ?_⟩
  intro x hx
  have h := List.eq_of_mem_replicate hx
  rw [h]

end FundR3

#print axioms FundR3.price_projection
#print axioms FundR3.rollover_exact
#print axioms FundR3.rollover_blocked
#print axioms FundR3.observed_g3
#print axioms FundR3.misses_every_deadline
