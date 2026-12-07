module

public import Chan.Defs.Order.IntervalAlg
public import Chan.Defs.Path.Symmetry

public section

namespace Chan.Proofs.OrderIntervals

open Chan.Defs.Order Chan.Defs.Path

variable {P Q : Type _} [LinearOrder P] [LinearOrder Q]

/-! ## M0：包含与同向升降 -/

example (a : Bar P) : a.contains a := by
  grind

example {a b c : Bar P} (hab : a.contains b) (hbc : b.contains c) :
    a.contains c := by
  grind

example {a b : Bar P} (hab : a.contains b) (hba : b.contains a) :
    a = b := by
  grind

example (a : Bar P) : ¬ a.strictUp a := by
  grind

example {a b c : Bar P} (hab : a.strictUp b) (hbc : b.strictUp c) :
    a.strictUp c := by
  grind

example (a b : Bar P) :
    a.contains b ∨ b.contains a ∨ a.strictUp b ∨ a.strictDown b := by
  grind

example {a b : Bar P} (h : a.strictUp b) :
    ¬ a.contains b ∧ ¬ b.contains a ∧ ¬ a.strictDown b := by
  grind

example (b : Bar P) :
    Bar.ofNonemptyInterval b.toNonemptyInterval = b := by
  grind

example (b : NonemptyInterval P) :
    (Bar.ofNonemptyInterval b).toNonemptyInterval = b := by
  grind

/-! ## M1：两区间的重叠与缺口 -/

example (a b : Bar P) :
    overlaps a b ↔ ∃ p, (a.lo ≤ p ∧ p ≤ a.hi) ∧ (b.lo ≤ p ∧ p ≤ b.hi) := by
  grind

example (a b : Bar P) :
    overlaps a b ↔ a.lo ≤ b.hi ∧ b.lo ≤ a.hi := by
  grind

example (a : Bar P) : overlaps a a := by
  grind

example (a b : Bar P) : overlaps a b ↔ overlaps b a := by
  grind

example {a b : Bar P} (h : a.contains b) : overlaps a b := by
  grind

example {a b : Bar P} (h : a.hi = b.lo) : overlaps a b := by
  grind

example (a b : Bar P) :
    overlaps a b ↔ ¬ gapUp a b ∧ ¬ gapDown a b := by
  grind

example {a b : Bar P} (h : gapUp a b) : ¬ gapDown a b := by
  grind

example {a b : Bar P} (h : gapUp a b) : a.strictUp b := by
  grind

example (a b : Bar P) (h : overlaps a b) (p : P) :
    ((interInterval a b h).lo ≤ p ∧ p ≤ (interInterval a b h).hi) ↔
      (a.lo ≤ p ∧ p ≤ a.hi) ∧ (b.lo ≤ p ∧ p ≤ b.hi) := by
  grind

example (a b : Bar P) (h : overlaps a b) :
    a.contains (interInterval a b h) ∧ b.contains (interInterval a b h) := by
  grind

example (a b c : Bar P) (h : overlaps a b)
    (hac : a.contains c) (hbc : b.contains c) : (interInterval a b h).contains c := by
  grind

/-! ## M1：多区间的公共交与包络 -/

example (a : Bar P) (bs : List (Bar P)) :
    overlapsList a bs ↔
      ∃ p, (a.lo ≤ p ∧ p ≤ a.hi) ∧ ∀ b ∈ bs, b.lo ≤ p ∧ p ≤ b.hi := by
  grind

example (a : Bar P) (bs : List (Bar P)) :
    overlapsList a bs ↔ ∀ x ∈ a :: bs, ∀ y ∈ a :: bs, x.lo ≤ y.hi := by
  grind

example (a : Bar P) (bs : List (Bar P)) :
    overlapsList a bs ↔ ∀ x ∈ a :: bs, ∀ y ∈ a :: bs, overlaps x y := by
  grind

example (a : Bar P) : overlapsList a [] := by
  grind

example (a b : Bar P) : overlapsList a [b] ↔ overlaps a b := by
  grind

example {a c : Bar P} {bs ds : List (Bar P)}
    (h : (a :: bs).Perm (c :: ds)) : overlapsList a bs ↔ overlapsList c ds := by
  grind

example {a c : Bar P} {bs ds : List (Bar P)}
    (h : ∀ x ∈ c :: ds, x ∈ a :: bs) (hab : overlapsList a bs) : overlapsList c ds := by
  grind

example (bs : List (Bar P)) :
    overlapsList? bs ↔ bs ≠ [] ∧ ∃ p, ∀ b ∈ bs, b.lo ≤ p ∧ p ≤ b.hi := by
  grind

example (a : Bar P) (bs : List (Bar P)) :
    (hullInterval a bs).contains a := by
  grind

example (a : Bar P) (bs : List (Bar P)) {b : Bar P} (hb : b ∈ bs) :
    (hullInterval a bs).contains b := by
  grind

example (a c : Bar P) (bs : List (Bar P))
    (hca : c.contains a) (hcb : ∀ b ∈ bs, c.contains b) :
    c.contains (hullInterval a bs) := by
  grind

example (a : Bar P) (bs : List (Bar P)) :
    ∃ x ∈ a :: bs, (hullInterval a bs).lo = x.lo := by
  grind

example (a : Bar P) (bs : List (Bar P)) :
    ∃ x ∈ a :: bs, (hullInterval a bs).hi = x.hi := by
  grind

example {a c : Bar P} {bs ds : List (Bar P)}
    (h : (a :: bs).Perm (c :: ds)) : hullInterval a bs = hullInterval c ds := by
  grind

/-! ## M1：相对位置 -/

example (a b : CoreHull P) : (relPos a b).Holds a b := by
  grind

example {a b : CoreHull P} {k : RelPos} (h : k.Holds a b) :
    relPos a b = k := by
  grind

example (a b : CoreHull P) (k : RelPos) :
    k.Holds a b ↔ relPos a b = k := by
  grind

/-- 交换两个对象后的标签：上下互换，核重叠不变。 -/
@[expose] def relPosSwap : RelPos → RelPos
  | .separatedUp => .separatedDown
  | .separatedDown => .separatedUp
  | .expansionUp => .expansionDown
  | .expansionDown => .expansionUp
  | .coresOverlap => .coresOverlap

example (a b : CoreHull P) : relPos b a = relPosSwap (relPos a b) := by
  grind

example (a : CoreHull P) : relPos a a = .coresOverlap := by
  grind

example (a b : CoreHull P) :
    relPos a b = .separatedUp ↔ a.hull.hi < b.hull.lo := by
  grind

example (a b : CoreHull P) :
    relPos a b = .expansionUp ↔ a.core.hi < b.core.lo ∧ b.hull.lo ≤ a.hull.hi := by
  grind

example (a b : CoreHull P) :
    relPos a b = .coresOverlap ↔ overlaps a.core b.core := by
  grind

example {a b : CoreHull P}
    (h : relPos a b = .expansionUp ∨ relPos a b = .expansionDown) :
    overlaps a.hull b.hull := by
  grind

example (f : OrderEmb P Q) {a b : CoreHull P} {a' b' : CoreHull Q}
    (hac : a'.core = mapBarEmb f a.core) (hah : a'.hull = mapBarEmb f a.hull)
    (hbc : b'.core = mapBarEmb f b.core) (hbh : b'.hull = mapBarEmb f b.hull) :
    relPos a' b' = relPos a b := by
  grind

example {a b : CoreHull P} {a' b' : CoreHull (OrderDual P)}
    (hac : a'.core = dualBar a.core) (hah : a'.hull = dualBar a.hull)
    (hbc : b'.core = dualBar b.core) (hbh : b'.hull = dualBar b.hull) :
    relPos a' b' = relPosSwap (relPos a b) := by
  grind

/-! ## M0：单调预处理映射 -/

example (q : Quantizer P Q) {a b : Bar P} (h : a.contains b) :
    (q.mapBar a).contains (q.mapBar b) := by
  grind

example (q : Quantizer P Q) {a b : Bar P} (h : overlaps a b) :
    overlaps (q.mapBar a) (q.mapBar b) := by
  grind

example (q : Quantizer P Q) {a : Bar P} {bs : List (Bar P)}
    (h : overlapsList a bs) : overlapsList (q.mapBar a) (bs.map q.mapBar) := by
  grind

example (q : Quantizer P Q) (a : Bar P) (bs : List (Bar P)) :
    q.mapBar (hullInterval a bs) = hullInterval (q.mapBar a) (bs.map q.mapBar) := by
  grind

example (q : Quantizer P Q) {a b : Bar P}
    (h : gapUp (q.mapBar a) (q.mapBar b)) : gapUp a b := by
  grind

end Chan.Proofs.OrderIntervals
