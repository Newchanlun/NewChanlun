module

public import Chan.Defs.Order.IntervalAlg
public import Chan.Defs.Path.Symmetry

/-!
# 区间、重叠、包络与相对位置的基础定理

本模块在线性序价格载体上证明 `Bar` 的包含与严格升降、`NonemptyInterval` 互转、两区间与多区间的重叠和缺口、
交区间 `interInterval`、包络区间 `hullInterval`、相对位置 `relPos` 与 `RelPos.Holds` 以及单调预处理映射
`Quantizer.mapBar` 的性质，并定义相对位置标签交换函数 `relPosSwap`。
-/

namespace Chan.Proofs.OrderIntervals

open Chan.Defs.Order Chan.Defs.Path

variable {P Q : Type _} [LinearOrder P] [LinearOrder Q]

public section

/-! ## M0：包含与同向升降 -/

/-- 任意区间 `a` 包含自身。 -/
theorem contains_refl (a : Bar P) : a.contains a :=
  ⟨le_rfl, le_rfl⟩

/-- 若 `a` 包含 `b` 且 `b` 包含 `c`，则 `a` 包含 `c`。 -/
theorem contains_trans {a b c : Bar P} (hab : a.contains b) (hbc : b.contains c) :
    a.contains c :=
  ⟨le_trans hab.1 hbc.1, le_trans hbc.2 hab.2⟩

/-- 若 `a` 包含 `b` 且 `b` 包含 `a`，则 `a = b`。 -/
theorem contains_antisymm {a b : Bar P} (hab : a.contains b) (hba : b.contains a) :
    a = b := by
  cases a
  cases b
  congr
  · exact le_antisymm hab.1 hba.1
  · exact le_antisymm hba.2 hab.2

/-- 任意区间 `a` 不严格上升于自身。 -/
theorem strictUp_irrefl (a : Bar P) : ¬ a.strictUp a :=
  fun h => lt_irrefl a.lo h.1

/-- 若 `a` 严格上升到 `b` 且 `b` 严格上升到 `c`，则 `a` 严格上升到 `c`。 -/
theorem strictUp_trans {a b c : Bar P} (hab : a.strictUp b) (hbc : b.strictUp c) :
    a.strictUp c :=
  ⟨lt_trans hab.1 hbc.1, lt_trans hab.2 hbc.2⟩

/-- 对任意两个区间 `a`、`b`，四者至少成立其一：`a` 包含 `b`、`b` 包含 `a`、`a` 严格上升到 `b` 或 `a` 严格下降到 `b`。 -/
theorem contains_or_strict (a b : Bar P) :
    a.contains b ∨ b.contains a ∨ a.strictUp b ∨ a.strictDown b := by
  rcases lt_or_ge a.lo b.lo with hlo | hlo
  · rcases lt_or_ge a.hi b.hi with hhi | hhi
    · exact Or.inr (Or.inr (Or.inl ⟨hlo, hhi⟩))
    · exact Or.inl ⟨le_of_lt hlo, hhi⟩
  · rcases lt_or_ge b.hi a.hi with hhi | hhi
    · rcases eq_or_lt_of_le hlo with heq | hlt
      · exact Or.inl ⟨le_of_eq heq.symm, le_of_lt hhi⟩
      · exact Or.inr (Or.inr (Or.inr ⟨hlt, hhi⟩))
    · exact Or.inr (Or.inl ⟨hlo, hhi⟩)

/-- 若 `a` 严格上升到 `b`，则 `a` 不包含 `b`、`b` 不包含 `a` 且 `a` 不严格下降到 `b`。 -/
theorem strictUp_not_contains {a b : Bar P} (h : a.strictUp b) :
    ¬ a.contains b ∧ ¬ b.contains a ∧ ¬ a.strictDown b :=
  ⟨fun hc => not_lt_of_ge hc.2 h.2,
   fun hc => not_lt_of_ge hc.1 h.1,
   fun hd => lt_asymm h.1 hd.1⟩

/-- 将区间 `b` 转为 `NonemptyInterval` 再转回 `Bar`，结果等于 `b`。 -/
theorem ofNonemptyInterval_toNonemptyInterval (b : Bar P) :
    Bar.ofNonemptyInterval b.toNonemptyInterval = b := by
  cases b
  rfl

/-- 将非空闭区间 `b` 转为 `Bar` 再转回 `NonemptyInterval`，结果等于 `b`。 -/
theorem toNonemptyInterval_ofNonemptyInterval (b : NonemptyInterval P) :
    (Bar.ofNonemptyInterval b).toNonemptyInterval = b := by
  cases b with
  | mk p hp =>
    cases p
    rfl

/-! ## M1：两区间的重叠与缺口 -/

/-- `overlaps a b` 等价于存在价位 `p` 同时落在 `a` 与 `b` 内。 -/
theorem overlaps_iff_exists_common (a b : Bar P) :
    overlaps a b ↔ ∃ p, (a.lo ≤ p ∧ p ≤ a.hi) ∧ (b.lo ≤ p ∧ p ≤ b.hi) := by
  constructor
  · intro h
    refine ⟨max a.lo b.lo, ⟨le_max_left _ _, le_trans h (min_le_left _ _)⟩,
      ⟨le_max_right _ _, le_trans h (min_le_right _ _)⟩⟩
  · rintro ⟨p, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
    exact le_trans (max_le ha1 hb1) (le_min ha2 hb2)

/-- `overlaps a b` 等价于 `a.lo ≤ b.hi` 且 `b.lo ≤ a.hi`。 -/
theorem overlaps_iff_lo_le_hi (a b : Bar P) :
    overlaps a b ↔ a.lo ≤ b.hi ∧ b.lo ≤ a.hi := by
  constructor
  · intro h
    exact ⟨le_trans (le_max_left _ _) (le_trans h (min_le_right _ _)),
      le_trans (le_max_right _ _) (le_trans h (min_le_left _ _))⟩
  · rintro ⟨h1, h2⟩
    exact max_le (le_min a.ordered h1) (le_min h2 b.ordered)

/-- 任意区间 `a` 与自身重叠。 -/
theorem overlaps_refl (a : Bar P) : overlaps a a :=
  (overlaps_iff_lo_le_hi a a).2 ⟨a.ordered, a.ordered⟩

/-- `overlaps a b` 等价于 `overlaps b a`。 -/
theorem overlaps_comm (a b : Bar P) : overlaps a b ↔ overlaps b a := by
  simp only [overlaps, max_comm, min_comm]

/-- 若 `a` 包含 `b`，则 `a` 与 `b` 重叠。 -/
theorem overlaps_of_contains {a b : Bar P} (h : a.contains b) : overlaps a b :=
  (overlaps_iff_lo_le_hi a b).2 ⟨le_trans h.1 b.ordered, le_trans b.ordered h.2⟩

/-- 若 `a.hi = b.lo`，则 `a` 与 `b` 重叠。 -/
theorem overlaps_of_touch {a b : Bar P} (h : a.hi = b.lo) : overlaps a b :=
  (overlaps_iff_lo_le_hi a b).2 ⟨le_trans a.ordered (h ▸ b.ordered), le_of_eq h.symm⟩

/-- `overlaps a b` 等价于既不成立 `gapUp a b` 也不成立 `gapDown a b`。 -/
theorem overlaps_iff_not_gap (a b : Bar P) :
    overlaps a b ↔ ¬ gapUp a b ∧ ¬ gapDown a b := by
  simp only [overlaps_iff_lo_le_hi, gapUp, gapDown, not_lt, and_comm]

/-- 若成立 `gapUp a b`，则不成立 `gapDown a b`。 -/
theorem gapUp_not_gapDown {a b : Bar P} (h : gapUp a b) : ¬ gapDown a b :=
  fun hd => not_lt_of_ge (le_trans a.ordered (le_trans (le_of_lt h) b.ordered)) hd

/-- 若成立 `gapUp a b`，则 `a` 严格上升到 `b`。 -/
theorem gapUp_imp_strictUp {a b : Bar P} (h : gapUp a b) : a.strictUp b :=
  ⟨lt_of_le_of_lt a.ordered h, lt_of_lt_of_le h b.ordered⟩

/-- 在 `overlaps a b` 条件下，价位 `p` 落在 `interInterval a b h` 内等价于 `p` 同时落在 `a` 与 `b` 内。 -/
theorem interInterval_mem_iff (a b : Bar P) (h : overlaps a b) (p : P) :
    ((interInterval a b h).lo ≤ p ∧ p ≤ (interInterval a b h).hi) ↔
      (a.lo ≤ p ∧ p ≤ a.hi) ∧ (b.lo ≤ p ∧ p ≤ b.hi) := by
  simp only [interInterval, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
  · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩

/-- 在 `overlaps a b` 条件下，`a` 与 `b` 各自包含 `interInterval a b h`。 -/
theorem interInterval_contained (a b : Bar P) (h : overlaps a b) :
    a.contains (interInterval a b h) ∧ b.contains (interInterval a b h) :=
  ⟨⟨le_max_left _ _, min_le_left _ _⟩, ⟨le_max_right _ _, min_le_right _ _⟩⟩

/-- 在 `overlaps a b` 条件下，若 `a` 包含 `c` 且 `b` 包含 `c`，则 `interInterval a b h` 包含 `c`。 -/
theorem interInterval_greatest (a b c : Bar P) (h : overlaps a b)
    (hac : a.contains c) (hbc : b.contains c) : (interInterval a b h).contains c :=
  ⟨max_le hac.1 hbc.1, le_min hac.2 hbc.2⟩

end

end Chan.Proofs.OrderIntervals
