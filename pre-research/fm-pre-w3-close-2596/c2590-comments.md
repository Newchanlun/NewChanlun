
https://github.com/Newchanlun/NewChanlun/issues/2590#issuecomment-7481573080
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


https://github.com/Newchanlun/NewChanlun/issues/2590#issuecomment-7483658084
## 冻结陈述清单

非作者反例先行（Mac，`gpt-6.2-astra`，`xhigh`）的结论：草稿 51 条可冻结 51 条，须改 0 条，须删 0 条；界内检查 3,231,344 个满足前提的输入，没有反例；306 次单战术探针里 11 条被一步证完，核验者判断它们都不是空洞陈述。核验者另指出票面第 5 项与第 7 项缺具体见证，并给了五个用 `decide` 验过的见证；主控把它们整理成下面第二个文件（证明体换回 `sorry` 占位，入库时进 `formal_math/ChanTest/`）。报告：https://github.com/Newchanlun/NewChanlun/blob/dfb6a983d0065c9f8eac5f3e6ea8194461774db1/pre-research/fm-pre-w3-cex-fm12/REPORT.md 。第一个文件与立项草稿逐字节相同。

### `Fm12Stmts.lean`

51 条 `theorem`，7517 字节，SHA-256 `db4844e1232ae472a10c41f05daa54892b26c5a2bca8bbc6107d658bcb562f75`。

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

### `Fm12Witnesses.lean`

5 条 `theorem`，1620 字节，SHA-256 `e3884c4da5950d2d950363ecd131d22e95cb8bd17e7f9a565b0a844c1314758c`。

```lean
module

public import Chan.Defs.Order.IntervalAlg
public import Mathlib.Order.Fin.Basic

@[expose] public section

namespace ChanTest.OrderIntervalsWitnesses

open Chan.Defs.Order

/-- 价格取 `Fin 4`。 -/
abbrev Price := Fin 4

/-- 单价区间。 -/
def point (p : Price) : Bar Price := ⟨p, p, le_rfl⟩

/-- 把每个价格都映到 0 的预处理映射。 -/
def flat : Quantizer Price Price := ⟨fun _ => 0, fun _ => le_rfl⟩

/-- 以两个端价为端点的闭区间。 -/
def seg (x y : Price) : Bar Price :=
  ⟨min x y, max x y, le_trans (min_le_left x y) (le_max_left x y)⟩

theorem flat_loses_gapUp : gapUp (point 0) (point 2) ∧
    ¬ gapUp (flat.mapBar (point 0)) (flat.mapBar (point 2)) := by sorry

theorem flat_loses_gapDown : gapDown (point 2) (point 0) ∧
    ¬ gapDown (flat.mapBar (point 2)) (flat.mapBar (point 0)) := by sorry

theorem joined_three_no_common : (2 : Price) < 3 ∧ (0 : Price) < 3 ∧ (0 : Price) < 1 ∧
    (seg 2 3).hi = (seg 3 0).hi ∧ (seg 3 0).lo = (seg 0 1).lo ∧
    overlaps (seg 2 3) (seg 3 0) ∧ overlaps (seg 3 0) (seg 0 1) ∧
    ¬ overlapsList (seg 2 3) [seg 3 0, seg 0 1] := by sorry

theorem touch_single_price : (seg 0 1).hi = (seg 1 2).lo ∧ overlaps (seg 0 1) (seg 1 2) ∧
    (∀ p : Price, ((seg 0 1).lo ≤ p ∧ p ≤ (seg 0 1).hi ∧
      (seg 1 2).lo ≤ p ∧ p ≤ (seg 1 2).hi) ↔ p = 1) := by sorry

theorem joined_three_single_price : overlapsList (seg 2 3) [seg 3 0, seg 0 2] ∧
    (∀ p : Price, (∀ b ∈ [seg 2 3, seg 3 0, seg 0 2], b.lo ≤ p ∧ p ≤ b.hi) ↔ p = 2) := by sorry

end ChanTest.OrderIntervalsWitnesses
```

冻结之后：入库定理的名字、绑定元与类型须与上面逐条一致，只把 `by sorry` 换成证明；可以加 `private` 辅助引理。证不出不改陈述，交不可证报告。


https://github.com/Newchanlun/NewChanlun/issues/2590#issuecomment-7484247040
## 第一级证明的结果与主控的证明后核对

**阶梯读数（冻结 56 条：51 条定理加 5 条见证）**：第一级（Mac，请求的模型是 `gemini-4-neon`，`thought_level` 取 `high`；提供方回报实际运行的是 `gemini-4-neon-high`）证出 56 条，未证出 0 条。按作者的逐条表，49 条第一轮证出，7 条第二轮证出（`overlapsList_iff_forall_lo_le_hi`、`overlapsList_iff_pairwise_overlaps`、`overlapsList_perm`、`overlapsList_of_superset`、`hullInterval_lo_attained`、`hullInterval_hi_attained`、`hullInterval_perm`；作者说明第二轮是修正三处变量名之后重新构建）。没有定理升到第二级。

**分支**：`proof/fm12-order-intervals`，头 `aee45941fcd0d9950a6c854ab4ae8a2b40512735`，基线是主干 `4f151271be6c716cac7cea797d02f02b5a54b4cd`，四个提交，差分是新增 `formal_math/Chan/Proofs/OrderIntervals.lean`（545 行）与 `formal_math/ChanTest/OrderIntervalsWitnesses.lean`（60 行）。未开 PR。

**主控在本机核对的事项**（主控是陈述的作者，不是证明的作者）：

- 用脚本把两个分支文件与冻结文件 `Fm12Stmts.lean`（SHA-256 `db4844e1232ae472a10c41f05daa54892b26c5a2bca8bbc6107d658bcb562f75`）、`Fm12Witnesses.lean`（SHA-256 `e3884c4da5950d2d950363ecd131d22e95cb8bd17e7f9a565b0a844c1314758c`）逐条比对：去掉注释、规范化空白后，56 条 `theorem` 的签名（名字到 `:=` 之前）与 5 个辅助定义的全文相同；`OrderIntervals.lean` 另有 8 条 `private theorem`，两个文件都没有冻结清单以外的公开声明。
- 在分支头的 `formal_math` 源码上，本机断网 `lake build --wfail Chan.Proofs.OrderIntervals ChanTest.OrderIntervalsWitnesses` 退出 0（Lean 4.36.0，只读包缓存）。
- 对 56 条定理逐条 `#print axioms`：出现的公理只有 `propext`、`Classical.choice`、`Quot.sound`。
- 在两个分支文件里检索 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`partial`、`extern`、`set_option`、`#eval`，没有命中。

**作者回报、主控没有复核的事项**：全包 `lake build --wfail` 退出 0（首次并行构建时 `ChanExplore.PenBudgetExhaustive` 以 137 退出，限 4 线程重跑通过）；预检输出 `PRECHECK GREEN OK aee45941fcd0d9950a6c854ab4ae8a2b40512735 role=proof`；主干公开定理里没有检索到与冻结清单同题的；依赖用只读金源的只读链接；任务目录镜像提交 `4670771d275588fce0f60d8f7882f236f9876631`。

**下一步**：与 #2591、#2592、#2593 甲组的证明分支合成一张 PR，跑七步闸门，送非作者独立核验。


https://github.com/Newchanlun/NewChanlun/issues/2590#issuecomment-7484655667
本票的证明分支已与另外三张票的证明分支合成 PR #2600（头 `916353180ee9fe04fc55eadd01e1ed82776edb21`，基线 `cf482eae3b411769f6e7de4813453fdbf59e94ec`），已派非作者独立核验。

https://github.com/Newchanlun/NewChanlun/issues/2590#issuecomment-7487601037
## PR #2600 已合入

- 合入提交（squash）：`703d9e2c18c6b604016e41f6fcc149f0f4abe38e`，已在 `origin/main` 的历史里；PR 读回 `state=MERGED`、`mergedAt=2026-12-07T15:45:53Z`、`baseRefName=main`。合入命令带 `--match-head-commit cd9e89935693e3babb67f89b83fc11cb8a7240bd`。
- 合入所依据的非作者独立核验：https://github.com/Newchanlun/NewChanlun/pull/2600#issuecomment-7487382992 （`PASS`，绑定头 `cd9e89935693e3babb67f89b83fc11cb8a7240bd`、基线 `cbad303db76b8496c8764e51ff1494ce2008c9f9`、`patch-id` `3a3d853a82e213ee043517163842a48082b2e613`）。合入时主干仍是该基线；该头上 `ci-ok`（check-run `146754229745`）与 `DevSkim`（check-run `146753817543`）都由 App `15368` 给出 `completed/success`。
- 这张 PR 先后派了六轮非作者核验，PR 上有五条核验记录：前两轮 `BLOCK`（文档串四处与正文三句的措辞），第三轮 `PASS`；之后因主干前进追平三次，各派一轮独立重验，其中第一次追平的那一轮在出结论前因主干再次前进被取消，后两轮都是 `PASS`。
- 合入提交的 `formal_math` 子树的树对象与核验过的头相同（`08198de01555ab55c0d752f1de53976de5fb4a65`）。

本票待证清单各项的定理已在主干。票暂不关：涉及台账登记的收尾随 W3 的台账批次做。



https://github.com/Newchanlun/NewChanlun/issues/2590#issuecomment-7497199837
## 结论：待证清单逐项对账（FM-12）

记录人：W3 主控（Claude Fable 5.2）。下列定理都在主干 `dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7`，随 PR #2600 入库。下表省略前缀的定理名均在 `Chan.Proofs.OrderIntervals` 下；区间运算、`RelPos.Holds` 和 `Quantizer.mapBar` 在 `Chan.Defs.Order` 下，见证已写全名。

| 待证清单 | 结论 | 入库声明 |
|---|---|---|
| 1. `overlaps a b` 等价于存在公共价位 | 定理 | `overlaps_iff_exists_common`；另有端点形式 `overlaps_iff_lo_le_hi` |
| 2. `overlapsList a bs` 等价于存在价位落在每一项内 | 定理 | `overlapsList_iff_exists_common`；端点形式 `overlapsList_iff_forall_lo_le_hi`（`a :: bs` 中任意两项 `x.lo ≤ y.hi`）；两两重叠形式 `overlapsList_iff_pairwise_overlaps`；可选版 `overlapsList?_iff_exists_common` |
| 3. `hullInterval a bs` 覆盖各项且是最小的 | 定理 | `hullInterval_contains_head`、`hullInterval_contains_mem`、`hullInterval_least` |
| 4. `relPos` 的返回值满足 `RelPos.Holds`；五种情形互斥且穷尽 | 定理 | `relPos_holds`、`relPos_eq_of_holds`、`relPos_holds_iff`（`k.Holds a b` 当且仅当 `relPos a b = k`，由此五种情形恰有一种成立） |
| 5. `Quantizer.mapBar` 保持 `overlaps`；缺口不保持的反例 | 定理加反例 | 保持：`mapBar_overlaps`（另有 `mapBar_contains`、`mapBar_overlapsList`、`mapBar_hullInterval`）。缺口不保持：`ChanTest.OrderIntervalsWitnesses.flat_loses_gapUp`、`ChanTest.OrderIntervalsWitnesses.flat_loses_gapDown`。反方向成立：`mapBar_gap_reflect`（像上有向上缺口则原区间有向上缺口） |
| 6. `interInterval` 的成员刻画 | 定理 | `interInterval_mem_iff`；另有 `interInterval_contained`、`interInterval_greatest` |
| 7. 见证：三段首尾相接而公共部分为空；只在一个价位相触算重叠 | 内核见证 | `ChanTest.OrderIntervalsWitnesses.joined_three_no_common`、`ChanTest.OrderIntervalsWitnesses.touch_single_price`、`ChanTest.OrderIntervalsWitnesses.joined_three_single_price` |

票面注明移到 FM-15 的「折线特例下三段之交等于首末两段之交」见 #2593 的结论。

没有未决项，没有不可证报告。阶梯读数：冻结 56 条，第一级证出 56 条（https://github.com/Newchanlun/NewChanlun/issues/2590 上的第一级读数评论）。本票的证明 PR 不改台账。需要更新 `formalization.yaml` 或 `HISTORY.md` 的登记，由 `decl` 角色在 FM-12 至 FM-15 四票的收尾 PR 中合批处理。

**核对与附记**：本评论的草稿经非作者核对（Mac，`gpt-6.2-astra`，`xhigh`；报告与证据在 https://github.com/Newchanlun/NewChanlun/tree/06aa3d117bdaedb511efeb670ada4a20daa71383/pre-research/fm-pre-w3-close-check ）。核对者在主干 `dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7` 上对表内声明逐个 `#check`、读签名核对了每一项；它对草稿给的结论是 `BLOCK`，阻断的是草稿里的措辞，不涉及主干证明。上文已照它给的逐句替换清单改过，替换句用的是它的原文。本票在 W3 的台账收尾 PR 合入后关闭。


https://github.com/Newchanlun/NewChanlun/issues/2590#issuecomment-7500746313
关票（2026-12-08）。待证清单的逐项对账见本票上一条结论评论（经非作者核对后发布）。票面验收末条说的台账登记已随 W3 的 `decl` 收尾 PR #2620 进主干（合入提交 `a6d35343b5f2b951467e40bd0edb765ee8e93712`，登记的是台账 B-7 与 B-27；本票的证明没有另外的台账改动）。W3 五张票的阶梯读数汇总发在 #2596。记录人：W3 主控（Claude Fable 5.2）。
