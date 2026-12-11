import SkipReplay.Reserve
import SkipReplay.Average

namespace SkipReplay

def rows (u : UnitOfProfit) (ss : List Slot) : List Row := ss.map fun s => project u ⟨s,qty s⟩

private theorem receipt_rows (ss : List Slot) : closedRows (receipt ss) = ss.map (fun s => ⟨s,qty s⟩) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change Fill.mk s (qty s) :: closedRows (receipt ss) = _
    rw [ih]; rfl

private theorem receipt_measure (u : UnitOfProfit) (ss : List Slot) :
    measure u (receipt ss) = rate (rows u ss) := by
  simp [measure,receipt_rows,rows,List.map_map,Function.comp_def]

/-- 删单前后都是真实执行读数。原订单的可行性和跳过后尾单的现金线，
    加上盘面门（价格、信号、容量、期限），不以“记录相同”为前提。 -/
theorem skip_scores (u : UnitOfProfit) (pre tail : List Slot) (x : Slot) (c : ℤ)
    (M : ∀ s ∈ pre ++ x::tail, executableMarket s)
    (original : reserve (pre ++ x::tail) ≤ c) (past : reserve pre ≤ c)
    (buffer : reserve tail ≤ c+gains pre) :
    measure u (run fixed (flat c) (all (pre++x::tail))).2 = rate (rows u (pre++x::tail)) ∧
    measure u (run fixed (flat c) (skipAt pre.length (pre++x::tail))).2 = rate (rows u (pre++tail)) := by
  have mp : ∀ z ∈ pre, executableMarket z := fun z hz => M z (List.mem_append_left _ hz)
  have mt : ∀ z ∈ tail, executableMarket z := fun z hz =>
    M z (List.mem_append_right _ (List.mem_cons_of_mem _ hz))
  have op := (reserve_iff _ _ (le_trans (reserve_nonneg _) original) M).mpr original
  have sp := (skip_trace_iff pre tail x c mp mt past).mpr buffer
  rw [op,sp,receipt_measure]
  refine ⟨rfl,?_⟩
  change rate ((closedRows (receipt pre ++ .pass :: receipt tail)).map (project u)) = _
  have drop : closedRows (receipt pre ++ .pass :: receipt tail) = closedRows (receipt (pre ++ tail)) := by
    simp [closedRows, receipt, List.filterMap_append]
  rw [drop]
  exact receipt_measure _ _

/-- 消费同一次真实重跑。当剩余操作有正时长，预先指定的槽能严格改善读数
    当且仅当其原单笔速率低于原组合速率。 -/
theorem fixed_skip_gain_iff (u : UnitOfProfit) (pre tail : List Slot) (x : Slot) (c : ℤ)
    (M : ∀ s ∈ pre ++ x::tail, executableMarket s)
    (original : reserve (pre ++ x::tail) ≤ c) (past : reserve pre ≤ c)
    (buffer : reserve tail ≤ c+gains pre)
    (pos : 0 < (project u ⟨x,qty x⟩).time)
    (others : 0 < timeSum (rows u (pre++tail))) :
    ∃ old new : ℚ,
      measure u (run fixed (flat c) (all (pre++x::tail))).2 = some old ∧
      measure u (run fixed (flat c) (skipAt pre.length (pre++x::tail))).2 = some new ∧
      (old < new ↔ (project u ⟨x,qty x⟩).profit / (project u ⟨x,qty x⟩).time < old) := by
  have scores := skip_scores u pre tail x c M original past buffer
  rw [scores.1,scores.2]
  have o : 0 < timeSum (rows u pre ++ rows u tail) := by simpa [rows,List.map_append] using others
  simpa [rows,List.map_append] using drop_iff (rows u pre) (rows u tail) (project u ⟨x,qty x⟩) pos o

/-- 股数不同而仍有两腿真实成交：逐笔价格收益率相等，并不要求金额相等。 -/
theorem per_share_invariant (s : Slot) (k l : ℕ) :
    project .priceReturn ⟨s,k⟩ = project .priceReturn ⟨s,l⟩ := rfl

end SkipReplay
