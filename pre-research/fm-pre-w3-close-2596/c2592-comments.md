
https://github.com/Newchanlun/NewChanlun/issues/2592#issuecomment-7481575487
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


https://github.com/Newchanlun/NewChanlun/issues/2592#issuecomment-7483955044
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


https://github.com/Newchanlun/NewChanlun/issues/2592#issuecomment-7484654240
## 甲组第一级证明的结果与主控的证明后核对

**阶梯读数（甲组，冻结 32 条）**：第一级（Mac，请求的模型是 `gemini-4-neon`，`thought_level` 取 `high`；提供方回报实际运行的是 `gemini-4-neon-high`）自己证的 27 条证出 27 条，按作者的逐条表其中 3 条第二轮证出（`dualBar_injective`、`sameOrderType_overlaps`、`sameOrderType_overlapsList?`）。另 5 条（`compress_sameOrderType`、`common_bar_model`、`bar_natural_invariant`、`small_model_reduction`、`nonnatural_witness`）按作者回报是从 `gpt-6.2-astra` 在陈述设计评审时写的草稿移植的（镜像提交 `de1fe80ac634fc0fe6041d44e10089a94492e7db` 的 `pre-research/fm-pre-w3-cex-fm14/`），移植成功 5 条，不计入第一级读数。没有定理升到第二级。

**分支**：`proof/fm14-symmetry-basics`，头 `fc0332a9b0abd4a886b66f27edc6fdbe36b5ba33`，基线是主干 `4f151271be6c716cac7cea797d02f02b5a54b4cd`，一个提交，差分是新增 `formal_math/Chan/Proofs/SymmetryBasics.lean` 一个文件（466 行）。

**主控在本机核对的事项**（主控是陈述的作者，不是证明的作者）：

- 用脚本把分支文件与冻结文件 `Fm14Frozen.lean`（SHA-256 `c1e6447015d40c83dcac1f26e6928481752b55ac07d8603f97ca8da83654a7d7`）逐条比对：去掉注释、规范化空白后，32 条 `theorem` 的签名（名字到 `:=` 之前）与 8 个辅助定义的全文相同；分支文件另有 7 条 `private theorem` 与 1 个 `private def`，没有冻结清单以外的公开声明。
- 在分支头的 `formal_math` 源码上，本机断网 `lake build --wfail Chan.Proofs.SymmetryBasics` 退出 0（Lean 4.36.0，只读包缓存）。
- 对 32 条定理逐条 `#print axioms`：出现的公理只有 `propext`、`Classical.choice`、`Quot.sound`。
- 在分支文件里检索 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`partial`、`extern`、`set_option`、`#eval`，没有命中。

**作者回报、主控没有复核的事项**：全包 `lake build --wfail` 退出 0；预检输出 `PRECHECK GREEN OK fc0332a9b0abd4a886b66f27edc6fdbe36b5ba33 role=proof`；作者自己的内核级比对脚本输出 `EXACT_MATCH_OK`；依赖用只读金源的只读链接；任务目录镜像提交 `18ae2f3c7a91cd05a913314ffbca2bc49658ac33`。

**PR**：本分支与 #2590、#2591、#2593 甲组的证明分支合成 PR #2600，已派非作者独立核验。


https://github.com/Newchanlun/NewChanlun/issues/2592#issuecomment-7487604003
## PR #2600 已合入

- 合入提交（squash）：`703d9e2c18c6b604016e41f6fcc149f0f4abe38e`，已在 `origin/main` 的历史里；PR 读回 `state=MERGED`、`mergedAt=2026-12-07T15:45:53Z`、`baseRefName=main`。合入命令带 `--match-head-commit cd9e89935693e3babb67f89b83fc11cb8a7240bd`。
- 合入所依据的非作者独立核验：https://github.com/Newchanlun/NewChanlun/pull/2600#issuecomment-7487382992 （`PASS`，绑定头 `cd9e89935693e3babb67f89b83fc11cb8a7240bd`、基线 `cbad303db76b8496c8764e51ff1494ce2008c9f9`、`patch-id` `3a3d853a82e213ee043517163842a48082b2e613`）。合入时主干仍是该基线；该头上 `ci-ok`（check-run `146754229745`）与 `DevSkim`（check-run `146753817543`）都由 App `15368` 给出 `completed/success`。
- 这张 PR 先后派了六轮非作者核验，PR 上有五条核验记录：前两轮 `BLOCK`（文档串四处与正文三句的措辞），第三轮 `PASS`；之后因主干前进追平三次，各派一轮独立重验，其中第一次追平的那一轮在出结论前因主干再次前进被取消，后两轮都是 `PASS`。
- 合入提交的 `formal_math` 子树的树对象与核验过的头相同（`08198de01555ab55c0d752f1de53976de5fb4a65`）。

本票甲组（区间表）的定理已在主干。乙组（段表的小模型）待冻结；`F2` 的处置已随 PR #2601 进主干（`Seg` 不改），乙组可以接着做。



https://github.com/Newchanlun/NewChanlun/issues/2592#issuecomment-7493496177
## 乙组冻结陈述清单（段表的小模型）

**可以冻结的依据**：`F2` 的处置已随 PR #2601 进主干（`Chan.Defs.Alt.Seg` 不改）。

四个辅助定义与三条陈述出自非作者（`gpt-6.2-astra`）在小模型设计评审里给出的最终建议（报告：https://github.com/Newchanlun/NewChanlun/blob/de1fe80ac634fc0fe6041d44e10089a94492e7db/pre-research/fm-pre-w3-cex-fm14/SMALL-MODEL.md ）。主控把它们放进命名空间 `Chan.Proofs.SmallModelSegs`，补了文档串，签名与定义体照评审给的原文。评审报告它在任务草稿里已有通过内核检查的证明（同一镜像提交的 `pre-research/fm-pre-w3-cex-fm14/`）；入库时移植那些草稿并注明出处，这三条不计入第一级读数。

评审对段表小模型给的两点说明：段表用 `Fin (4 * n)`（一段有值域低点、值域高点、入口价、出口价四个价格）；要固定方向与来源骨架，因为来源跨度有无限多种，只固定长度与价格格不能使段表穷举有限。

冻结文件 `pack/w3-stmts/Fm14BFrozen.lean`，在孤立分支 `pack/w3-stmts` 的提交 `9bd14c19b444ebd06f910451252eff7a74404a38`。3 条 `theorem`，2674 字节，SHA-256 `5d579f4cd29df8efead4337718aa668cbe0845dccce13a6a826ad26cd7534820`。主控在主干 `47b8cdd626e3e3ed93d7ceff7c1cb5e697da7295` 的源码上本机过了类型检查。这三条的陈述没有另派一轮反例先行：它们由非作者给出，主控只做了命名空间与文档串的整理。

```lean
module

public import Chan.Defs.Alt.Basic
public import Chan.Proofs.SymmetryBasics

@[expose] public section

namespace Chan.Proofs.SmallModelSegs

open Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt

universe u v
variable {P : Type u} {Q : Type v} [LinearOrder P] [LinearOrder Q]

/-! ## 辅助定义 -/

/-- 段表的方向与来源骨架：逐段取（方向，来源跨度）。 -/
def segShape (xs : List (Seg P)) := xs.map fun s => (s.dir, s.source)

/-- 一段的四个价格，依次是值域低点、值域高点、入口价、出口价。 -/
def segPrice (s : Seg P) : Fin 4 → P
  | 0 => s.range.lo
  | 1 => s.range.hi
  | 2 => s.entry
  | 3 => s.exit

/-- 两张段表端点序型相同：方向与来源骨架相同，且任取两个下标与两个价格位置，比较的结果相同。 -/
def SameSegOrderType (xs : List (Seg P)) (ys : List (Seg Q)) : Prop :=
  segShape xs = segShape ys ∧
  ∀ (i j : Nat) (a b : Seg P) (c d : Seg Q),
    xs[i]? = some a → xs[j]? = some b →
    ys[i]? = some c → ys[j]? = some d → ∀ k l : Fin 4,
    (segPrice a k ≤ segPrice b l ↔ segPrice c k ≤ segPrice d l)

/-- 小段表经一个严格保序嵌入逐项取像得到原段表。 -/
def SegImage {m : Nat} (cs : List (Seg (Fin m))) (xs : List (Seg P)) : Prop :=
  ∃ f : OrderEmb (Fin m) P, cs.map (Seg.mapEmb f) = xs

/-! ## 段表的小模型 -/

/-- 两张段表端点序型相同，当且仅当它们是同一张 `Fin m` 小段表在两个严格保序嵌入下的像，
其中 `m` 不超过表长的四倍。 -/
theorem common_seg_model {xs : List (Seg P)} {ys : List (Seg Q)} :
    SameSegOrderType xs ys ↔
      ∃ m ≤ 4 * xs.length, ∃ cs : List (Seg (Fin m)),
        SegImage cs xs ∧ SegImage cs ys := by sorry

/-- 每张段表都有一张 `Fin (4 * xs.length)` 上端点序型相同的段表。 -/
theorem seg_model_exists (xs : List (Seg P)) :
    ∃ ys : List (Seg (Fin (4 * xs.length))), SameSegOrderType xs ys := by sorry

/-- 固定方向与来源骨架 `shape`。若对原域中每张骨架为 `shape` 的段表 `xs` 和小格上每张同端点序型的段表 `ys`，
都有 `Φ xs ↔ φ ys`，且 `φ` 对 `Fin (4 * shape.length)` 上每张骨架为 `shape` 的段表都成立，
则 `Φ` 对原域中每张骨架为 `shape` 的段表都成立。 -/
theorem seg_model_reduction (shape : List (Dir × Span))
    (Φ : List (Seg P) → Prop) (φ : List (Seg (Fin (4 * shape.length))) → Prop)
    (hΦ : ∀ xs ys, segShape xs = shape → SameSegOrderType xs ys → (Φ xs ↔ φ ys))
    (hsmall : ∀ ys, segShape ys = shape → φ ys) :
    ∀ xs, segShape xs = shape → Φ xs := by sorry

end Chan.Proofs.SmallModelSegs
```


https://github.com/Newchanlun/NewChanlun/issues/2592#issuecomment-7493691913
## 乙组（段表的小模型）入库分支与主控的核对

**读数**：乙组 3 条都是移植，不计入第一级读数。证明工位（Mac，请求的模型是 `gemini-4-neon`，`thought_level` 取 `high`；提供方回报实际运行的是 `gemini-4-neon-high`）回报：三条定理的证明移植自 `gpt-6.2-astra` 的设计评审草稿（镜像提交 `de1fe80ac634fc0fe6041d44e10089a94492e7db` 的 `pre-research/fm-pre-w3-cex-fm14/Design.lean`），三条 `private` 引理里 `charts`、`eqSeg` 是移植，`price_map` 的证明体是它自己改写的。

**分支**：`proof/fm14-small-model-segs`，头 `ff8774d7ee4968f1f6c398a8f7497015e61a666e`，基线是主干 `47b8cdd626e3e3ed93d7ceff7c1cb5e697da7295`，一个提交，差分是新增 `formal_math/Chan/Proofs/SmallModelSegs.lean` 一个文件（193 行）。未开 PR。

**主控在本机核对的事项**：

- 用脚本把分支文件与冻结文件 `Fm14BFrozen.lean`（SHA-256 `5d579f4cd29df8efead4337718aa668cbe0845dccce13a6a826ad26cd7534820`）逐条比对：去掉注释、规范化空白后，3 条 `theorem` 的签名（名字到 `:=` 之前）与 4 个辅助定义的全文相同；没有冻结清单以外的公开声明。
- 在主干 `47b8cdd626e3e3ed93d7ceff7c1cb5e697da7295` 的 `formal_math` 源码上放入该文件，本机断网 `lake build --wfail Chan.Proofs.SmallModelSegs` 退出 0。
- 三条定理逐条 `#print axioms`：出现的公理只有 `propext`、`Classical.choice`、`Quot.sound`。
- 在分支文件里检索 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`partial`、`extern`、`set_option`、`#eval`，没有命中。

**作者回报、主控没有复核的事项**：全包 `lake build --wfail` 退出 0（`LEAN_NUM_THREADS=4`）；依赖用只读金源的只读绑定；任务目录镜像提交 `cb8939620cbfc19f384dad2b2ca42c73c080db1c`。

**下一步**：并入 W3 的第二张证明 PR。


https://github.com/Newchanlun/NewChanlun/issues/2592#issuecomment-7494185698
乙组的证明分支已与另外三条证明分支合成 PR #2617（分支 `proof/fm-w3-foundation-batch2`，头 `7171ee197302ab0a101903ffd29b2ff4ec73a53e`，基线 `47b8cdd626e3e3ed93d7ceff7c1cb5e697da7295`），已送非作者独立核验。

https://github.com/Newchanlun/NewChanlun/issues/2592#issuecomment-7496868244
## PR #2617 已合入

PR #2617（W3 第二批证明，八个新文件，93 条公开定理）已合入主干，squash 提交 `dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7`（2026-12-07T21:35:13Z）。主控读回：PR 状态 `MERGED`，基线分支 `main`；`git fetch` 后 `origin/main` 的头就是这个提交，`git diff --stat fa9999e3f319e75ba7956ab8e1396d678a97f0e4 dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7` 是 8 个文件 10158 行新增，`formal_math` 子树的树对象是 `1bbcfd433405168e0e75740bff0a38ccd597fd22`，与独立核验绑定的头上相同。

经过：第一轮非作者独立核验 `BLOCK`（14 处文档串与 2 处正文，https://github.com/Newchanlun/NewChanlun/pull/2617#issuecomment-7495082551 ），照替换清单返修；第二轮 `PASS`（https://github.com/Newchanlun/NewChanlun/pull/2617#issuecomment-7496147747 ，绑定头 `d57c5b1a75fd9c688ab190a99a02995319bc9077`、基线 `42ffbe3f4d9b96bcb28611cf54d8e13734683e5d`）；之后主干进了 PR #2615，主控按 `shipping.md` 现行条款方向 A 做机械重绑定（https://github.com/Newchanlun/NewChanlun/pull/2617#issuecomment-7496851174 ），合入头 `ed7c3de40132e1849169253e815ece6bcf7fbf2a`，其上 `ci-ok`、`DevSkim`、`formal-math-pr` 均通过。

入库文件与对应的票：`Chan/Proofs/AltBasics.lean`（#2593 乙组，39 条公开定理，`dir_flip_flip` 为文件内私有引理）；`Chan/Proofs/SmallModelSegs.lean`（#2592 乙组，3 条）；`Chan/Proofs/PenStateMachine.lean`、`ChanTest/PenStateMachineWitnesses.lean`、`ChanTest/PenTransitionCounterexamples.lean`（#2596 第一组，14 条加 9 条见证）；`Chan/Proofs/RhythmBasics.lean`、`Chan/Proofs/RhythmBlindDraft.lean`、`ChanTest/RhythmWitnesses.lean`（#2596 第二、三组，17 条加 7 条等价定理加 4 条见证）。


https://github.com/Newchanlun/NewChanlun/issues/2592#issuecomment-7497202122
## 结论：待证清单逐项对账（FM-14）

记录人：W3 主控（Claude Fable 5.2）。下列定理都在主干 `dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7`。省略前缀的区间表定理名均在 `Chan.Proofs.SymmetryBasics` 下（PR #2600），段表定理在 `Chan.Proofs.SmallModelSegs` 下（PR #2617）；定义 `dualBar` 和 `SmallModel.compress` 在 `Chan.Defs.Path` 下。

| 待证清单 | 结论 | 入库声明 |
|---|---|---|
| 1. 对偶是对合 | 定理 | `dualBar_dualBar`（两次取 `dualBar` 再经 `embUndual` 换价后等于原区间）；另有 `dualBar_injective` |
| 2. 严格保序嵌入保持重叠、包含、缺口 | 定理 | 重叠引用主干已有的 `Chan.Proofs.InterfaceLaws.mapBarEmb_overlaps`；包含 `mapBarEmb_contains`；缺口 `mapBarEmb_gapUp`、`mapBarEmb_gapDown`；同向升降 `mapBarEmb_strictUp`、`mapBarEmb_strictDown`。都是当且仅当。对偶下的对应：`dualBar_contains`、`dualBar_gapUp`、`dualBar_gapDown`、`dualBar_strictUp`、`dualBar_strictDown` |
| 3. 小模型定理 | 定理 | 区间表：`common_bar_model`（两张表端点序型相同，当且仅当它们是同一张 `Fin m` 小表在两个严格保序嵌入下的像，`m` 不超过表长的两倍）、`bar_natural_invariant`、`small_model_reduction`（固定表长 `n`，前提与结论见该定理的文档串，小格是 `Fin (2 * n + 1)`）。与受锁的 `SmallModel.compress` 的关系：`compress_sameOrderType`。段表：`Chan.Proofs.SmallModelSegs.common_seg_model`、`Chan.Proofs.SmallModelSegs.seg_model_exists`、`Chan.Proofs.SmallModelSegs.seg_model_reduction`（小格是 `Fin (4 * n)`，固定方向与来源骨架） |
| 4. 适用范围的反面 | 内核见证 | `nonnatural_witness`（`Fin 4` 上的单点区间表满足 `HasBelow`，它的压缩表不满足） |

立项稿已按端点序型写归约；非作者设计评审补入共同小表的回嵌证书、自然性桥和反面见证，并将原价格域放宽到任意宇宙层。把 `common_bar_model` 用在原表自身，便得到票面要求的逐项取像等式，所用小域为某个 `Fin m`，其中 `m ≤ 2 * n`。固定的 `Fin (2 * n + 1)` 用于全称检查，不要求整个搜索格嵌回原价格域。

没有未决项，没有不可证报告。阶梯读数：甲组冻结 32 条，其中 27 条第一级证出，5 条是移植；乙组 3 条都是移植。本票的证明 PR 不改台账。需要更新 `formalization.yaml` 或 `HISTORY.md` 的登记，由 `decl` 角色在 FM-12 至 FM-15 四票的收尾 PR 中合批处理。

**核对与附记**：本评论的草稿经非作者核对（Mac，`gpt-6.2-astra`，`xhigh`；报告与证据在 https://github.com/Newchanlun/NewChanlun/tree/06aa3d117bdaedb511efeb670ada4a20daa71383/pre-research/fm-pre-w3-close-check ）。核对者在主干 `dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7` 上对表内声明逐个 `#check`、读签名核对了每一项；它对草稿给的结论是 `BLOCK`，阻断的是草稿里的措辞，不涉及主干证明。上文已照它给的逐句替换清单改过，替换句用的是它的原文。本票在 W3 的台账收尾 PR 合入后关闭。


https://github.com/Newchanlun/NewChanlun/issues/2592#issuecomment-7500749190
关票（2026-12-08）。待证清单的逐项对账见本票上一条结论评论（经非作者核对后发布）。票面验收末条说的台账登记已随 W3 的 `decl` 收尾 PR #2620 进主干（合入提交 `a6d35343b5f2b951467e40bd0edb765ee8e93712`，登记的是台账 B-7 与 B-27；本票的证明没有另外的台账改动）。W3 五张票的阶梯读数汇总发在 #2596。记录人：W3 主控（Claude Fable 5.2）。
