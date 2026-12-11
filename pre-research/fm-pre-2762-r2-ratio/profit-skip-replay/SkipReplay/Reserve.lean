import SkipReplay.Machine

namespace SkipReplay
def qty (s : Slot) := s.enter.ticket
def gain (s : Slot) := net s (qty s)
def debit (s : Slot) := cost s.enter (qty s)
def recorded (s : Slot) : Mark := .closed ⟨s,qty s⟩
def receipt (ss : List Slot) : List Mark := ss.map recorded
def gains (ss : List Slot) := (ss.map gain).sum
def executableMarket (s : Slot) : Prop := buyOK s.enter (qty s) ∧ sellOK s (qty s)

/-- 从剩余订单的开仓支出和闭合净额反向求最小起始现金，完全不读取策略成交行。 -/
def reserve : List Slot → ℤ
  | [] => 0
  | s::ss => max (debit s) (reserve ss - gain s)

theorem reserve_nonneg (ss : List Slot) : 0 ≤ reserve ss := by
  cases ss with
  | nil => rfl
  | cons s ss =>
    apply le_trans _ (le_max_left _ _)
    unfold debit cost
    positivity

/-- 预算线可接合；原方案能跑完便已蕴含前缀可跑完。 -/
theorem reserve_append (p q : List Slot) :
    reserve (p++q) = max (reserve p) (reserve q - gains p) := by
  induction p with
  | nil => simp [reserve,gains,max_eq_right (reserve_nonneg q)]
  | cons s ss ih =>
    simp only [List.cons_append,reserve,ih,gains,List.map_cons,List.sum_cons]
    omega

theorem fixed_one (c : ℤ) (s : Slot) (m : executableMarket s) :
    step fixed (flat c) (true,s) =
      if debit s ≤ c then
        if 0 ≤ c + gain s then (flat (c + gain s),recorded s)
        else (⟨c-debit s,some ⟨s.enter,qty s⟩⟩,.boughtOnly (qty s))
      else (flat c,.miss) := by
  have h : c - debit s + proceeds s.leave (qty s) = c + gain s := by
    unfold debit gain net; ring
  change buyOK s.enter s.enter.ticket ∧ sellOK s s.enter.ticket at m
  rcases m with ⟨a,b⟩
  change c - debit s + proceeds s.leave s.enter.ticket = c + gain s at h
  simp only [step,enterNow,fixed,Entry.seen,flat,Bool.not_true, Bool.false_eq_true,↓reduceIte,
    Option.isSome_none,a,true_and]
  change closeNow s (if debit s ≤ c then
      (⟨c-debit s,some ⟨s.enter,qty s⟩⟩,.boughtOnly (qty s))
      else (flat c,.miss)) = _
  split_ifs with cash close
  · simp [closeNow,b,qty,h,close,recorded,flat]
  · simp [closeNow,b,qty,h,close]
  · rfl

/-- 真实全程重放等于每个预定数量的完整双腿成交行，当且仅当起账现金够储备线。 -/
theorem reserve_iff (ss : List Slot) (c : ℤ) (cash : 0 ≤ c)
    (M : ∀ s ∈ ss, executableMarket s) :
    (run fixed (flat c) (all ss)).2 = receipt ss ↔ reserve ss ≤ c := by
  induction ss generalizing c with
  | nil => simp [all,run,receipt,reserve,cash]
  | cons s ss ih =>
    have m := M s (by simp)
    have ms : ∀ z ∈ ss, executableMarket z := fun z hz => M z (by simp [hz])
    simp only [all,List.map_cons,run,receipt]
    rw [fixed_one c s m]
    split_ifs with hc hx
    · change recorded s :: (run fixed (flat (c+gain s)) (all ss)).2 = recorded s :: receipt ss ↔ _
      rw [List.cons.injEq]
      simp only [true_and]
      rw [ih (c+gain s) hx ms]
      simp [reserve,max_le_iff,hc]
    · simp [recorded,reserve,max_le_iff]
      have hr := reserve_nonneg ss
      omega
    · simp [recorded,reserve,max_le_iff,hc]

theorem terminal_cash (ss : List Slot) (c : ℤ) (M : ∀ s ∈ ss, executableMarket s)
    (cash : reserve ss ≤ c) : (run fixed (flat c) (all ss)).1 = flat (c+gains ss) := by
  induction ss generalizing c with
  | nil => simp [all,run,gains]
  | cons s ss ih =>
    have m := M s (by simp)
    have ms : ∀ z ∈ ss, executableMarket z := fun z hz => M z (by simp [hz])
    have hc : debit s ≤ c := le_trans (le_max_left _ _) cash
    have hs : reserve ss ≤ c + gain s := by
      have := le_trans (le_max_right _ _) cash
      omega
    have hx := le_trans (reserve_nonneg ss) hs
    simp only [all,List.map_cons,run,fixed_one c s m,ite_eq_left hc,ite_eq_left hx]
    change (run fixed (flat (c+gain s)) (all ss)).1 = _
    rw [ih _ ms hs]
    simp [gains,add_assoc]

/-- 同一开放机会表上，真正跳过指定槽：窗内其他已成回报与原输入一一匹配，
    恰当且仅当“跳过前的现金”足以独立负担剩余固定订单。 -/
theorem skip_trace_iff (pre tail : List Slot) (x : Slot) (c : ℤ)
    (pM : ∀ z ∈ pre, executableMarket z) (tM : ∀ z ∈ tail, executableMarket z)
    (cp : reserve pre ≤ c) :
    (run fixed (flat c) (skipAt pre.length (pre ++ x::tail))).2 =
      receipt pre ++ .pass :: receipt tail ↔ reserve tail ≤ c + gains pre := by
  have pos := le_trans (reserve_nonneg pre) cp
  have before := (reserve_iff pre c pos pM).mpr cp
  have after := terminal_cash pre c pM cp
  have restPos : 0 ≤ c+gains pre := by
    clear before after tM x
    induction pre generalizing c with
    | nil => simpa [gains] using pos
    | cons s ss ih =>
      have sm : ∀ z ∈ ss, executableMarket z := fun z hz => pM z (by simp [hz])
      have hs : reserve ss ≤ c + gain s := by
        have := le_trans (le_max_right _ _) cp; omega
      have h := ih (c+gain s) sm hs (le_trans (reserve_nonneg ss) hs)
      simpa [gains,add_assoc] using h
  rw [omit_at,run_append]
  simp only [before,after,run,step,enterNow,Bool.not_false,↓reduceIte,closeNow]
  simpa using (reserve_iff tail (c+gains pre) restPos tM)

theorem losing_skip_funded (pre tail : List Slot) (x : Slot) (c : ℤ)
    (original : reserve (pre++x::tail) ≤ c) (loss : gain x ≤ 0) :
    reserve pre ≤ c ∧ reserve tail ≤ c+gains pre := by
  rw [reserve_append] at original
  change max (reserve pre) (max (debit x) (reserve tail - gain x) - gains pre) ≤ c at original
  omega

end SkipReplay
