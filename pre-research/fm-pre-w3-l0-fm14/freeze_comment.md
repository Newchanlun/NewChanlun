## 冻结陈述清单（甲组：区间表）

非作者反例先行与小模型陈述设计评审（Mac，`gpt-6.2-astra`，`xhigh`）的结论：草稿 29 条可冻结 23 条，须改 6 条，须删 0 条；29 条在界内都没有反例。报告：https://github.com/Newchanlun/NewChanlun/blob/de1fe80ac634fc0fe6041d44e10089a94492e7db/pre-research/fm-pre-w3-cex-fm14/REPORT.md ；设计报告：https://github.com/Newchanlun/NewChanlun/blob/de1fe80ac634fc0fe6041d44e10089a94492e7db/pre-research/fm-pre-w3-cex-fm14/SMALL-MODEL.md 。

**须改的六条与主控的处理**

- 五条换价定理（`mapBarEmb_contains`、`mapBarEmb_gapUp`、`mapBarEmb_gapDown`、`mapBarEmb_strictUp`、`mapBarEmb_strictDown`）：草稿把源域与目标域写在同一个宇宙层，受锁的 `OrderEmb` 允许两者在不同层。主控把文件开头的变量声明改成三个独立的宇宙层，这样草稿里带 `OrderEmb` 的其余各条与三个辅助定义 `embComp`、`embDual`、`embQuantizer` 也一并放宽；这些连带放宽的签名没有单独过一轮非作者核验，改动只在宇宙层。
- `small_model_reduction`：草稿把原价格域限在零层宇宙。采用核验者的写法：原域判定 `Φ` 与固定小格 `Fin (2 * n + 1)` 上的判定 `φ` 分开，原域可在任意宇宙层。

**核验者指出的三处遗漏，已补进清单**

- 回嵌证书 `common_bar_model`：两张表端点序型相同，当且仅当它们是同一张 `Fin m` 小表（`m` 不超过表长的两倍）在两个严格保序嵌入下的像。核验者给的理由：不能要求整个搜索格 `Fin (2 * n + 1)` 嵌回原域（`Fin 1` 上的单点区间是反例）。
- 自然性到序型不变性的桥 `bar_natural_invariant`。
- 适用边界的见证 `nonnatural_witness`。
- 票面第 2 项里的重叠一条不另证，引用主干 `Chan.Proofs.InterfaceLaws.mapBarEmb_overlaps`。

**乙组（段表的小模型）暂不冻结**：核验者给了 `segShape`、`segPrice`、`SameSegOrderType`、`SegImage` 四个定义与 `common_seg_model`、`seg_model_exists`、`seg_model_reduction` 三条陈述（段表用 `Fin (4 * n)`，并固定方向与来源骨架）。它们读 `Chan.Defs.Alt.Seg` 的字段，与 #2593 乙组一样排在 #2296 冻结输入汇总第 3 条（`F2`）出正式结论之后。

核验者报告：区间压缩保序、区间归约与段归约在它的任务目录里都有通过内核检查的草稿（镜像提交 `de1fe80ac634fc0fe6041d44e10089a94492e7db` 的 `pre-research/fm-pre-w3-cex-fm14/`）。入库时小模型这几条的证明可以移植那些草稿，并注明出处；这几条不计入第一级的通过率。

文件在孤立分支 `pack/w3-stmts` 的提交 `907fe04797fb00ff48ff659ed9ff2a50e3008b4b`，目录 `pack/w3-stmts/`。

### `Fm14Frozen.lean`

32 条 `theorem`，7773 字节，SHA-256 `c1e6447015d40c83dcac1f26e6928481752b55ac07d8603f97ca8da83654a7d7`。

```lean
module

public import Chan.Defs.Path.Symmetry
public import Chan.Defs.Order.IntervalAlg

@[expose] public section

namespace Chan.Proofs.SymmetryBasics

open Chan.Defs.Order Chan.Defs.Path

universe u v w

variable {P : Type u} {Q : Type v} {R : Type w} [LinearOrder P] [LinearOrder Q] [LinearOrder R]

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

/-- 小表经一个严格保序嵌入逐项取像得到原表。 -/
def BarImage {m : Nat} (cs : List (Bar (Fin m))) (xs : List (Bar P)) : Prop :=
  ∃ f : OrderEmb (Fin m) P, cs.map (mapBarEmb f) = xs

/-- 域中存在一个价格严格低于表中每个低点。它对严格保序嵌入不自然。 -/
abbrev HasBelow (xs : List (Bar P)) : Prop :=
  ∃ p : P, ∀ b ∈ xs, p < b.lo

/-- 两张表端点序型相同，当且仅当它们是同一张 `Fin m` 小表在两个严格保序嵌入下的像，
其中 `m` 不超过表长的两倍。 -/
theorem common_bar_model {xs : List (Bar P)} {ys : List (Bar Q)} :
    SameOrderType xs ys ↔
      ∃ m ≤ 2 * xs.length, ∃ cs : List (Bar (Fin m)),
        BarImage cs xs ∧ BarImage cs ys := by sorry

/-- 两个判定在 `Fin m` 小表的像上都等于同一个小表判定 `test` 时，
它们在端点序型相同的两张表上真假相同。 -/
theorem bar_natural_invariant (Φ : List (Bar P) → Prop) (Ψ : List (Bar Q) → Prop)
    (test : ∀ m, List (Bar (Fin m)) → Prop)
    (hP : ∀ m (cs : List (Bar (Fin m))) (f : OrderEmb (Fin m) P),
      Φ (cs.map (mapBarEmb f)) ↔ test m cs)
    (hQ : ∀ m (cs : List (Bar (Fin m))) (g : OrderEmb (Fin m) Q),
      Ψ (cs.map (mapBarEmb g)) ↔ test m cs)
    {xs : List (Bar P)} {ys : List (Bar Q)} (h : SameOrderType xs ys) :
    Φ xs ↔ Ψ ys := by sorry

/-- 小模型归约：原域判定 `Φ` 与 `Fin (2 * n + 1)` 上的判定 `φ` 在端点序型相同的表上真假相同，
且 `φ` 对长度为 `n` 的小表都成立时，`Φ` 对原域上长度为 `n` 的表都成立。 -/
theorem small_model_reduction {n : Nat}
    (Φ : List (Bar P) → Prop) (φ : List (Bar (Fin (2 * n + 1))) → Prop)
    (hΦ : ∀ xs ys, xs.length = n → SameOrderType xs ys → (Φ xs ↔ φ ys))
    (hsmall : ∀ ys, ys.length = n → φ ys) :
    ∀ xs, xs.length = n → Φ xs := by sorry

/-- 适用边界的见证：`Fin 4` 上的单点区间表 `[[2,2]]` 满足 `HasBelow`，它的压缩表不满足。 -/
theorem nonnatural_witness :
    let xs : List (Bar (Fin 4)) := [⟨2, 2, by decide⟩]
    HasBelow xs ∧ ¬HasBelow (SmallModel.compress xs).cells := by sorry

end Chan.Proofs.SymmetryBasics
```

冻结之后：入库定理的名字、绑定元与类型须与上面逐条一致，只把 `by sorry` 换成证明；可以加 `private` 辅助引理。证不出不改陈述，交不可证报告。

