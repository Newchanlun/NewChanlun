## 立项草稿：Lean 陈述清单（未冻结）

主控（Claude Fable 5.2）按本票「做法」第 1 步写的陈述草稿，51 条 `theorem`，证明体都是 `sorry` 占位。文件 `Fm12Stmts.lean`，7517 字节，SHA-256 `db4844e1232ae472a10c41f05daa54892b26c5a2bca8bbc6107d658bcb562f75`。

- 已做：在主干 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4` 的 `formal_math` 源码上，本机断网用 `lake env lean` 过了类型检查（Lean 4.36.0，只读包缓存），除 `sorry` 警告外没有其他输出。
- 未做：非作者的反例先行与平凡战术探针。过了那一步才冻结；冻结版另发评论并附摘要。
- 命名空间、文件名与辅助定义是草稿，冻结前可以改。入库时证明进 `formal_math/Chan/Proofs/`。

```lean
module

public import Chan.Defs.Order.IntervalAlg
public import Chan.Defs.Path.Symmetry

public section

namespace Chan.Proofs.OrderIntervals

open Chan.Defs.Order Chan.Defs.Path

variable {P Q : Type _} [LinearOrder P] [LinearOrder Q]

/-! ## M0：包含与同向升降 -/

theorem contains_refl (a : Bar P) : a.contains a := by sorry

theorem contains_trans {a b c : Bar P} (hab : a.contains b) (hbc : b.contains c) :
    a.contains c := by sorry

theorem contains_antisymm {a b : Bar P} (hab : a.contains b) (hba : b.contains a) :
    a = b := by sorry

theorem strictUp_irrefl (a : Bar P) : ¬ a.strictUp a := by sorry

theorem strictUp_trans {a b c : Bar P} (hab : a.strictUp b) (hbc : b.strictUp c) :
    a.strictUp c := by sorry

theorem contains_or_strict (a b : Bar P) :
    a.contains b ∨ b.contains a ∨ a.strictUp b ∨ a.strictDown b := by sorry

theorem strictUp_not_contains {a b : Bar P} (h : a.strictUp b) :
    ¬ a.contains b ∧ ¬ b.contains a ∧ ¬ a.strictDown b := by sorry

theorem ofNonemptyInterval_toNonemptyInterval (b : Bar P) :
    Bar.ofNonemptyInterval b.toNonemptyInterval = b := by sorry

theorem toNonemptyInterval_ofNonemptyInterval (b : NonemptyInterval P) :
    (Bar.ofNonemptyInterval b).toNonemptyInterval = b := by sorry

/-! ## M1：两区间的重叠与缺口 -/

theorem overlaps_iff_exists_common (a b : Bar P) :
    overlaps a b ↔ ∃ p, (a.lo ≤ p ∧ p ≤ a.hi) ∧ (b.lo ≤ p ∧ p ≤ b.hi) := by sorry

theorem overlaps_iff_lo_le_hi (a b : Bar P) :
    overlaps a b ↔ a.lo ≤ b.hi ∧ b.lo ≤ a.hi := by sorry

theorem overlaps_refl (a : Bar P) : overlaps a a := by sorry

theorem overlaps_comm (a b : Bar P) : overlaps a b ↔ overlaps b a := by sorry

theorem overlaps_of_contains {a b : Bar P} (h : a.contains b) : overlaps a b := by sorry

theorem overlaps_of_touch {a b : Bar P} (h : a.hi = b.lo) : overlaps a b := by sorry

theorem overlaps_iff_not_gap (a b : Bar P) :
    overlaps a b ↔ ¬ gapUp a b ∧ ¬ gapDown a b := by sorry

theorem gapUp_not_gapDown {a b : Bar P} (h : gapUp a b) : ¬ gapDown a b := by sorry

theorem gapUp_imp_strictUp {a b : Bar P} (h : gapUp a b) : a.strictUp b := by sorry

theorem interInterval_mem_iff (a b : Bar P) (h : overlaps a b) (p : P) :
    ((interInterval a b h).lo ≤ p ∧ p ≤ (interInterval a b h).hi) ↔
      (a.lo ≤ p ∧ p ≤ a.hi) ∧ (b.lo ≤ p ∧ p ≤ b.hi) := by sorry

theorem interInterval_contained (a b : Bar P) (h : overlaps a b) :
    a.contains (interInterval a b h) ∧ b.contains (interInterval a b h) := by sorry

theorem interInterval_greatest (a b c : Bar P) (h : overlaps a b)
    (hac : a.contains c) (hbc : b.contains c) : (interInterval a b h).contains c := by sorry

/-! ## M1：多区间的公共交与包络 -/

theorem overlapsList_iff_exists_common (a : Bar P) (bs : List (Bar P)) :
    overlapsList a bs ↔
      ∃ p, (a.lo ≤ p ∧ p ≤ a.hi) ∧ ∀ b ∈ bs, b.lo ≤ p ∧ p ≤ b.hi := by sorry

theorem overlapsList_iff_forall_lo_le_hi (a : Bar P) (bs : List (Bar P)) :
    overlapsList a bs ↔ ∀ x ∈ a :: bs, ∀ y ∈ a :: bs, x.lo ≤ y.hi := by sorry

theorem overlapsList_iff_pairwise_overlaps (a : Bar P) (bs : List (Bar P)) :
    overlapsList a bs ↔ ∀ x ∈ a :: bs, ∀ y ∈ a :: bs, overlaps x y := by sorry

theorem overlapsList_nil (a : Bar P) : overlapsList a [] := by sorry

theorem overlapsList_singleton (a b : Bar P) : overlapsList a [b] ↔ overlaps a b := by sorry

theorem overlapsList_perm {a c : Bar P} {bs ds : List (Bar P)}
    (h : (a :: bs).Perm (c :: ds)) : overlapsList a bs ↔ overlapsList c ds := by sorry

theorem overlapsList_of_superset {a c : Bar P} {bs ds : List (Bar P)}
    (h : ∀ x ∈ c :: ds, x ∈ a :: bs) (hab : overlapsList a bs) : overlapsList c ds := by sorry

theorem overlapsList?_iff_exists_common (bs : List (Bar P)) :
    overlapsList? bs ↔ bs ≠ [] ∧ ∃ p, ∀ b ∈ bs, b.lo ≤ p ∧ p ≤ b.hi := by sorry

theorem hullInterval_contains_head (a : Bar P) (bs : List (Bar P)) :
    (hullInterval a bs).contains a := by sorry

theorem hullInterval_contains_mem (a : Bar P) (bs : List (Bar P)) {b : Bar P} (hb : b ∈ bs) :
    (hullInterval a bs).contains b := by sorry

theorem hullInterval_least (a c : Bar P) (bs : List (Bar P))
    (hca : c.contains a) (hcb : ∀ b ∈ bs, c.contains b) :
    c.contains (hullInterval a bs) := by sorry

theorem hullInterval_lo_attained (a : Bar P) (bs : List (Bar P)) :
    ∃ x ∈ a :: bs, (hullInterval a bs).lo = x.lo := by sorry

theorem hullInterval_hi_attained (a : Bar P) (bs : List (Bar P)) :
    ∃ x ∈ a :: bs, (hullInterval a bs).hi = x.hi := by sorry

theorem hullInterval_perm {a c : Bar P} {bs ds : List (Bar P)}
    (h : (a :: bs).Perm (c :: ds)) : hullInterval a bs = hullInterval c ds := by sorry

/-! ## M1：相对位置 -/

theorem relPos_holds (a b : CoreHull P) : (relPos a b).Holds a b := by sorry

theorem relPos_eq_of_holds {a b : CoreHull P} {k : RelPos} (h : k.Holds a b) :
    relPos a b = k := by sorry

theorem relPos_holds_iff (a b : CoreHull P) (k : RelPos) :
    k.Holds a b ↔ relPos a b = k := by sorry

/-- 交换两个对象后的标签：上下互换，核重叠不变。 -/
@[expose] def relPosSwap : RelPos → RelPos
  | .separatedUp => .separatedDown
  | .separatedDown => .separatedUp
  | .expansionUp => .expansionDown
  | .expansionDown => .expansionUp
  | .coresOverlap => .coresOverlap

theorem relPos_swap (a b : CoreHull P) : relPos b a = relPosSwap (relPos a b) := by sorry

theorem relPos_self (a : CoreHull P) : relPos a a = .coresOverlap := by sorry

theorem relPos_separatedUp_iff (a b : CoreHull P) :
    relPos a b = .separatedUp ↔ a.hull.hi < b.hull.lo := by sorry

theorem relPos_expansionUp_iff (a b : CoreHull P) :
    relPos a b = .expansionUp ↔ a.core.hi < b.core.lo ∧ b.hull.lo ≤ a.hull.hi := by sorry

theorem relPos_coresOverlap_iff (a b : CoreHull P) :
    relPos a b = .coresOverlap ↔ overlaps a.core b.core := by sorry

theorem relPos_expansion_imp_hulls_overlap {a b : CoreHull P}
    (h : relPos a b = .expansionUp ∨ relPos a b = .expansionDown) :
    overlaps a.hull b.hull := by sorry

theorem relPos_of_mapBarEmb (f : OrderEmb P Q) {a b : CoreHull P} {a' b' : CoreHull Q}
    (hac : a'.core = mapBarEmb f a.core) (hah : a'.hull = mapBarEmb f a.hull)
    (hbc : b'.core = mapBarEmb f b.core) (hbh : b'.hull = mapBarEmb f b.hull) :
    relPos a' b' = relPos a b := by sorry

theorem relPos_of_dualBar {a b : CoreHull P} {a' b' : CoreHull (OrderDual P)}
    (hac : a'.core = dualBar a.core) (hah : a'.hull = dualBar a.hull)
    (hbc : b'.core = dualBar b.core) (hbh : b'.hull = dualBar b.hull) :
    relPos a' b' = relPosSwap (relPos a b) := by sorry

/-! ## M0：单调预处理映射 -/

theorem mapBar_contains (q : Quantizer P Q) {a b : Bar P} (h : a.contains b) :
    (q.mapBar a).contains (q.mapBar b) := by sorry

theorem mapBar_overlaps (q : Quantizer P Q) {a b : Bar P} (h : overlaps a b) :
    overlaps (q.mapBar a) (q.mapBar b) := by sorry

theorem mapBar_overlapsList (q : Quantizer P Q) {a : Bar P} {bs : List (Bar P)}
    (h : overlapsList a bs) : overlapsList (q.mapBar a) (bs.map q.mapBar) := by sorry

theorem mapBar_hullInterval (q : Quantizer P Q) (a : Bar P) (bs : List (Bar P)) :
    q.mapBar (hullInterval a bs) = hullInterval (q.mapBar a) (bs.map q.mapBar) := by sorry

theorem mapBar_gap_reflect (q : Quantizer P Q) {a b : Bar P}
    (h : gapUp (q.mapBar a) (q.mapBar b)) : gapUp a b := by sorry

end Chan.Proofs.OrderIntervals
```

