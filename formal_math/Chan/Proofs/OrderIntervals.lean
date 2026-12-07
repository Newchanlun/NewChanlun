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

/-! ## M1：多区间的公共交与包络 -/

private theorem foldl_max_le_iff (f : Bar P → P) (x : P) (bs : List (Bar P)) (p : P) :
    bs.foldl (fun acc b => max acc (f b)) x ≤ p ↔ x ≤ p ∧ ∀ b ∈ bs, f b ≤ p := by
  induction bs generalizing x with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp, and_assoc]

private theorem le_foldl_min_iff (f : Bar P → P) (x : P) (bs : List (Bar P)) (p : P) :
    p ≤ bs.foldl (fun acc b => min acc (f b)) x ↔ p ≤ x ∧ ∀ b ∈ bs, p ≤ f b := by
  induction bs generalizing x with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, ih, le_min_iff, List.mem_cons, forall_eq_or_imp, and_assoc]

private theorem foldl_max_attained (f : Bar P → P) (a : Bar P) (bs : List (Bar P)) :
    ∃ x ∈ a :: bs, bs.foldl (fun acc b => max acc (f b)) (f a) = f x := by
  induction bs generalizing a with
  | nil => exact ⟨a, List.mem_cons_self, rfl⟩
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rcases le_total (f a) (f b) with hab | hba
    · rw [max_eq_right hab]
      obtain ⟨x, hx, heq⟩ := ih b
      exact ⟨x, List.mem_cons_of_mem a hx, heq⟩
    · rw [max_eq_left hba]
      obtain ⟨x, hx, heq⟩ := ih a
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨x, List.mem_cons_self, heq⟩
      · exact ⟨x, List.mem_cons_of_mem a (List.mem_cons_of_mem b hx), heq⟩

private theorem foldl_min_attained (f : Bar P → P) (a : Bar P) (bs : List (Bar P)) :
    ∃ x ∈ a :: bs, bs.foldl (fun acc b => min acc (f b)) (f a) = f x := by
  induction bs generalizing a with
  | nil => exact ⟨a, List.mem_cons_self, rfl⟩
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rcases le_total (f a) (f b) with hab | hba
    · rw [min_eq_left hab]
      obtain ⟨x, hx, heq⟩ := ih a
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨x, List.mem_cons_self, heq⟩
      · exact ⟨x, List.mem_cons_of_mem a (List.mem_cons_of_mem b hx), heq⟩
    · rw [min_eq_right hba]
      obtain ⟨x, hx, heq⟩ := ih b
      exact ⟨x, List.mem_cons_of_mem a hx, heq⟩

private theorem hullInterval_lo_eq (a : Bar P) (bs : List (Bar P)) :
    (hullInterval a bs).lo = bs.foldl (fun acc b => min acc b.lo) a.lo := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => exact ih _

private theorem hullInterval_hi_eq (a : Bar P) (bs : List (Bar P)) :
    (hullInterval a bs).hi = bs.foldl (fun acc b => max acc b.hi) a.hi := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => exact ih _

/-- `overlapsList a bs` 等价于存在价位 `p` 落在 `a` 内且落在 `bs` 的每一项内。 -/
theorem overlapsList_iff_exists_common (a : Bar P) (bs : List (Bar P)) :
    overlapsList a bs ↔
      ∃ p, (a.lo ≤ p ∧ p ≤ a.hi) ∧ ∀ b ∈ bs, b.lo ≤ p ∧ p ≤ b.hi := by
  constructor
  · intro h
    let p := bs.foldl (fun acc b => max acc b.lo) a.lo
    have hlo := (foldl_max_le_iff Bar.lo a.lo bs p).1 le_rfl
    have hhi := (le_foldl_min_iff Bar.hi a.hi bs p).1 h
    exact ⟨p, ⟨hlo.1, hhi.1⟩, fun b hb => ⟨hlo.2 b hb, hhi.2 b hb⟩⟩
  · rintro ⟨p, ⟨ha1, ha2⟩, hbs⟩
    exact le_trans ((foldl_max_le_iff Bar.lo a.lo bs p).2 ⟨ha1, fun b hb => (hbs b hb).1⟩)
      ((le_foldl_min_iff Bar.hi a.hi bs p).2 ⟨ha2, fun b hb => (hbs b hb).2⟩)

/-- `overlapsList a bs` 等价于对 `a :: bs` 中任意两项 `x`、`y`，都有 `x.lo ≤ y.hi`。 -/
theorem overlapsList_iff_forall_lo_le_hi (a : Bar P) (bs : List (Bar P)) :
    overlapsList a bs ↔ ∀ x ∈ a :: bs, ∀ y ∈ a :: bs, x.lo ≤ y.hi := by
  constructor
  · intro h x hx y hy
    obtain ⟨p, ha, hbs⟩ := (overlapsList_iff_exists_common a bs).1 h
    have hxp : x.lo ≤ p := by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha.1
      · exact (hbs x hx).1
    have hpy : p ≤ y.hi := by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ha.2
      · exact (hbs y hy).2
    exact le_trans hxp hpy
  · intro h
    obtain ⟨x, hx, hxe⟩ := foldl_max_attained Bar.lo a bs
    obtain ⟨y, hy, hye⟩ := foldl_min_attained Bar.hi a bs
    change bs.foldl (fun acc b => max acc b.lo) a.lo ≤ bs.foldl (fun acc b => min acc b.hi) a.hi
    rw [hxe, hye]
    exact h x hx y hy

/-- `overlapsList a bs` 等价于 `a :: bs` 中任意两项 `x`、`y` 满足 `overlaps x y`。 -/
theorem overlapsList_iff_pairwise_overlaps (a : Bar P) (bs : List (Bar P)) :
    overlapsList a bs ↔ ∀ x ∈ a :: bs, ∀ y ∈ a :: bs, overlaps x y := by
  rw [overlapsList_iff_forall_lo_le_hi]
  constructor
  · intro h x hx y hy
    exact (overlaps_iff_lo_le_hi x y).2 ⟨h x hx y hy, h y hy x hx⟩
  · intro h x hx y hy
    exact ((overlaps_iff_lo_le_hi x y).1 (h x hx y hy)).1

/-- 对任意区间 `a`，`overlapsList a []` 成立。 -/
theorem overlapsList_nil (a : Bar P) : overlapsList a [] :=
  a.ordered

/-- `overlapsList a [b]` 等价于 `overlaps a b`。 -/
theorem overlapsList_singleton (a b : Bar P) : overlapsList a [b] ↔ overlaps a b :=
  Iff.rfl

/-- 若 `a :: bs` 与 `c :: ds` 互为置换，则 `overlapsList a bs` 等价于 `overlapsList c ds`。 -/
theorem overlapsList_perm {a c : Bar P} {bs ds : List (Bar P)}
    (h : (a :: bs).Perm (c :: ds)) : overlapsList a bs ↔ overlapsList c ds := by
  rw [overlapsList_iff_forall_lo_le_hi, overlapsList_iff_forall_lo_le_hi]
  constructor
  · intro hab x hx y hy
    exact hab x (h.mem_iff.2 hx) y (h.mem_iff.2 hy)
  · intro hcd x hx y hy
    exact hcd x (h.mem_iff.1 hx) y (h.mem_iff.1 hy)

/-- 若 `c :: ds` 的每一项都在 `a :: bs` 中且 `overlapsList a bs` 成立，则 `overlapsList c ds` 成立。 -/
theorem overlapsList_of_superset {a c : Bar P} {bs ds : List (Bar P)}
    (h : ∀ x ∈ c :: ds, x ∈ a :: bs) (hab : overlapsList a bs) : overlapsList c ds := by
  rw [overlapsList_iff_forall_lo_le_hi] at hab ⊢
  intro x hx y hy
  exact hab x (h x hx) y (h y hy)

/-- `overlapsList? bs` 等价于 `bs` 非空且存在价位 `p` 落在 `bs` 的每一项内。 -/
theorem overlapsList?_iff_exists_common (bs : List (Bar P)) :
    overlapsList? bs ↔ bs ≠ [] ∧ ∃ p, ∀ b ∈ bs, b.lo ≤ p ∧ p ≤ b.hi := by
  cases bs with
  | nil => simp [overlapsList?]
  | cons a bs =>
    simp [overlapsList?, overlapsList_iff_exists_common]

/-- `hullInterval a bs` 包含首项 `a`。 -/
theorem hullInterval_contains_head (a : Bar P) (bs : List (Bar P)) :
    (hullInterval a bs).contains a :=
  ⟨((le_foldl_min_iff Bar.lo a.lo bs (hullInterval a bs).lo).1
      (hullInterval_lo_eq a bs ▸ le_rfl)).1,
   ((foldl_max_le_iff Bar.hi a.hi bs (hullInterval a bs).hi).1
      (hullInterval_hi_eq a bs ▸ le_rfl)).1⟩

/-- 若 `b` 属于 `bs`，则 `hullInterval a bs` 包含 `b`。 -/
theorem hullInterval_contains_mem (a : Bar P) (bs : List (Bar P)) {b : Bar P} (hb : b ∈ bs) :
    (hullInterval a bs).contains b :=
  ⟨((le_foldl_min_iff Bar.lo a.lo bs (hullInterval a bs).lo).1
      (hullInterval_lo_eq a bs ▸ le_rfl)).2 b hb,
   ((foldl_max_le_iff Bar.hi a.hi bs (hullInterval a bs).hi).1
      (hullInterval_hi_eq a bs ▸ le_rfl)).2 b hb⟩

/-- 若区间 `c` 包含 `a` 且包含 `bs` 的每一项，则 `c` 包含 `hullInterval a bs`。 -/
theorem hullInterval_least (a c : Bar P) (bs : List (Bar P))
    (hca : c.contains a) (hcb : ∀ b ∈ bs, c.contains b) :
    c.contains (hullInterval a bs) :=
  ⟨hullInterval_lo_eq a bs ▸
      (le_foldl_min_iff Bar.lo a.lo bs c.lo).2 ⟨hca.1, fun b hb => (hcb b hb).1⟩,
   hullInterval_hi_eq a bs ▸
      (foldl_max_le_iff Bar.hi a.hi bs c.hi).2 ⟨hca.2, fun b hb => (hcb b hb).2⟩⟩

/-- 存在 `a :: bs` 中的某一项 `x`，使得 `(hullInterval a bs).lo = x.lo`。 -/
theorem hullInterval_lo_attained (a : Bar P) (bs : List (Bar P)) :
    ∃ x ∈ a :: bs, (hullInterval a bs).lo = x.lo := by
  rw [hullInterval_lo_eq]
  exact foldl_min_attained Bar.lo a bs

/-- 存在 `a :: bs` 中的某一项 `x`，使得 `(hullInterval a bs).hi = x.hi`。 -/
theorem hullInterval_hi_attained (a : Bar P) (bs : List (Bar P)) :
    ∃ x ∈ a :: bs, (hullInterval a bs).hi = x.hi := by
  rw [hullInterval_hi_eq]
  exact foldl_max_attained Bar.hi a bs

/-- 若 `a :: bs` 与 `c :: ds` 互为置换，则 `hullInterval a bs = hullInterval c ds`。 -/
theorem hullInterval_perm {a c : Bar P} {bs ds : List (Bar P)}
    (h : (a :: bs).Perm (c :: ds)) : hullInterval a bs = hullInterval c ds := by
  have hmem : ∀ {u : Bar P} {vs : List (Bar P)} {x : Bar P},
      x ∈ u :: vs → (hullInterval u vs).contains x := by
    intro u vs x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hullInterval_contains_head x vs
    · exact hullInterval_contains_mem u vs hx
  apply contains_antisymm
  · exact hullInterval_least c (hullInterval a bs) ds
      (hmem (h.mem_iff.2 List.mem_cons_self))
      (fun b hb => hmem (h.mem_iff.2 (List.mem_cons_of_mem c hb)))
  · exact hullInterval_least a (hullInterval c ds) bs
      (hmem (h.mem_iff.1 List.mem_cons_self))
      (fun b hb => hmem (h.mem_iff.1 (List.mem_cons_of_mem a hb)))

end

end Chan.Proofs.OrderIntervals
