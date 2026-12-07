## 立项草稿：Lean 陈述清单（未冻结）

主控（Claude Fable 5.2）按本票「做法」第 1 步写的陈述草稿，29 条 `theorem`，证明体都是 `sorry` 占位。文件 `Fm14Stmts.lean`，6232 字节，SHA-256 `dd05a540ce41603b65ab6ca245c9fead0fe8a0570a33763ae93682fe4b1bb89a`。

- 已做：在主干 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4` 的 `formal_math` 源码上，本机断网用 `lake env lean` 过了类型检查（Lean 4.36.0，只读包缓存），除 `sorry` 警告外没有其他输出。
- 未做：非作者的反例先行与平凡战术探针。过了那一步才冻结；冻结版另发评论并附摘要。
- 命名空间、文件名与辅助定义是草稿，冻结前可以改。入库时证明进 `formal_math/Chan/Proofs/`。

```lean
module

public import Chan.Defs.Path.Symmetry
public import Chan.Defs.Order.IntervalAlg

@[expose] public section

namespace Chan.Proofs.SymmetryBasics

open Chan.Defs.Order Chan.Defs.Path

universe u v w

variable {P : Type u} {Q : Type u} {R : Type u} [LinearOrder P] [LinearOrder Q] [LinearOrder R]

/-! ## 辅助定义 -/

/-- 恒等换价。 -/
def embId : OrderEmb P P := ⟨fun x => x, fun _ _ => Iff.rfl⟩

/-- 换价的复合。 -/
def embComp (g : OrderEmb Q R) (f : OrderEmb P Q) : OrderEmb P R :=
  ⟨fun x => g.apply (f.apply x), fun a b => (g.le_iff _ _).trans (f.le_iff a b)⟩

/-- 换价在两侧同时取对偶。 -/
def embDual (f : OrderEmb P Q) : OrderEmb (OrderDual P) (OrderDual Q) :=
  ⟨fun x => OrderDual.toDual (f.apply (OrderDual.ofDual x)),
    fun a b => f.le_iff (OrderDual.ofDual b) (OrderDual.ofDual a)⟩

/-- 两次对偶回到原序。 -/
def embUndual : OrderEmb (OrderDual (OrderDual P)) P :=
  ⟨fun x => OrderDual.ofDual (OrderDual.ofDual x), fun _ _ => Iff.rfl⟩

/-- 严格保序嵌入是一个单调预处理映射。 -/
def embQuantizer (f : OrderEmb P Q) : Quantizer P Q :=
  ⟨f.apply, fun h => (f.le_iff _ _).2 h⟩

/-- 两张区间表的端点序型相同：等长，且任取两个下标，四种端点比较的结果逐一相同。
两张表的价格类型可以在不同的宇宙层。 -/
def SameOrderType {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    (xs : List (Bar S)) (ys : List (Bar T)) : Prop :=
  xs.length = ys.length ∧
    ∀ (i j : Nat) (x x' : Bar S) (y y' : Bar T),
      xs[i]? = some x → xs[j]? = some x' → ys[i]? = some y → ys[j]? = some y' →
        (x.lo ≤ x'.lo ↔ y.lo ≤ y'.lo) ∧ (x.lo ≤ x'.hi ↔ y.lo ≤ y'.hi) ∧
        (x.hi ≤ x'.lo ↔ y.hi ≤ y'.lo) ∧ (x.hi ≤ x'.hi ↔ y.hi ≤ y'.hi)

/-! ## 对偶 -/

theorem dualBar_injective : Function.Injective (dualBar (P := P)) := by sorry

theorem dualBar_dualBar (b : Bar P) : mapBarEmb embUndual (dualBar (dualBar b)) = b := by sorry

theorem dualBar_contains (a b : Bar P) :
    (dualBar a).contains (dualBar b) ↔ a.contains b := by sorry

theorem dualBar_gapUp (a b : Bar P) : gapUp (dualBar a) (dualBar b) ↔ gapDown a b := by sorry

theorem dualBar_gapDown (a b : Bar P) : gapDown (dualBar a) (dualBar b) ↔ gapUp a b := by sorry

theorem dualBar_strictUp (a b : Bar P) :
    (dualBar a).strictUp (dualBar b) ↔ a.strictDown b := by sorry

theorem dualBar_strictDown (a b : Bar P) :
    (dualBar a).strictDown (dualBar b) ↔ a.strictUp b := by sorry

/-! ## 换价 -/

theorem emb_injective (f : OrderEmb P Q) : Function.Injective f.apply := by sorry

theorem emb_strictMono (f : OrderEmb P Q) : StrictMono f.apply := by sorry

theorem mapBarEmb_injective (f : OrderEmb P Q) : Function.Injective (mapBarEmb f) := by sorry

theorem mapBarEmb_id (b : Bar P) : mapBarEmb embId b = b := by sorry

theorem mapBarEmb_comp (g : OrderEmb Q R) (f : OrderEmb P Q) (b : Bar P) :
    mapBarEmb (embComp g f) b = mapBarEmb g (mapBarEmb f b) := by sorry

theorem mapBarEmb_dualBar (f : OrderEmb P Q) (b : Bar P) :
    dualBar (mapBarEmb f b) = mapBarEmb (embDual f) (dualBar b) := by sorry

theorem mapBarEmb_eq_mapBar (f : OrderEmb P Q) (b : Bar P) :
    mapBarEmb f b = (embQuantizer f).mapBar b := by sorry

theorem mapBarEmb_contains (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).contains (mapBarEmb f b) ↔ a.contains b := by sorry

theorem mapBarEmb_gapUp (f : OrderEmb P Q) (a b : Bar P) :
    gapUp (mapBarEmb f a) (mapBarEmb f b) ↔ gapUp a b := by sorry

theorem mapBarEmb_gapDown (f : OrderEmb P Q) (a b : Bar P) :
    gapDown (mapBarEmb f a) (mapBarEmb f b) ↔ gapDown a b := by sorry

theorem mapBarEmb_strictUp (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).strictUp (mapBarEmb f b) ↔ a.strictUp b := by sorry

theorem mapBarEmb_strictDown (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).strictDown (mapBarEmb f b) ↔ a.strictDown b := by sorry

theorem mapBarEmb_strictAbove (f : OrderEmb P Q) (a : Bar P) (p : P) :
    strictAbove (mapBarEmb f a) (f.apply p) ↔ strictAbove a p := by sorry

theorem mapBarEmb_strictBelow (f : OrderEmb P Q) (a : Bar P) (p : P) :
    strictBelow (mapBarEmb f a) (f.apply p) ↔ strictBelow a p := by sorry

/-! ## 端点序型与压缩 -/

theorem sameOrderType_refl {S : Type v} [LinearOrder S] (xs : List (Bar S)) :
    SameOrderType xs xs := by sorry

theorem sameOrderType_symm {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    {xs : List (Bar S)} {ys : List (Bar T)} (h : SameOrderType xs ys) :
    SameOrderType ys xs := by sorry

theorem sameOrderType_trans {S : Type u} {T : Type v} {U : Type w}
    [LinearOrder S] [LinearOrder T] [LinearOrder U]
    {xs : List (Bar S)} {ys : List (Bar T)} {zs : List (Bar U)}
    (h1 : SameOrderType xs ys) (h2 : SameOrderType ys zs) : SameOrderType xs zs := by sorry

theorem sameOrderType_map_emb (f : OrderEmb P Q) (xs : List (Bar P)) :
    SameOrderType xs (xs.map (mapBarEmb f)) := by sorry

theorem compress_sameOrderType (bars : List (Bar P)) :
    SameOrderType bars (SmallModel.compress bars).cells := by sorry

theorem sameOrderType_overlaps {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    {a b : Bar S} {c d : Bar T} (h : SameOrderType [a, b] [c, d]) :
    overlaps a b ↔ overlaps c d := by sorry

theorem sameOrderType_overlapsList? {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    {xs : List (Bar S)} {ys : List (Bar T)} (h : SameOrderType xs ys) :
    overlapsList? xs ↔ overlapsList? ys := by sorry

/-- 小模型归约的起点陈述（待设计评审）：对端点序型不变的谓词，
长度为 n 的输入上的全称命题化为 `Fin (2 * n + 1)` 上的检查。 -/
theorem small_model_reduction {n : Nat}
    (Φ : ∀ (T : Type) [LinearOrder T], List (Bar T) → Prop)
    (hΦ : ∀ (S T : Type) [LinearOrder S] [LinearOrder T] (xs : List (Bar S)) (ys : List (Bar T)),
      SameOrderType xs ys → (Φ S xs ↔ Φ T ys))
    (hsmall : ∀ cells : List (Bar (Fin (2 * n + 1))), cells.length = n →
      Φ (Fin (2 * n + 1)) cells) :
    ∀ (T : Type) [LinearOrder T] (bars : List (Bar T)), bars.length = n → Φ T bars := by sorry

end Chan.Proofs.SymmetryBasics
```

