
https://github.com/Newchanlun/NewChanlun/issues/2593#issuecomment-7481576738
## 立项草稿：Lean 陈述清单（未冻结）

主控（Claude Fable 5.2）按本票「做法」第 1 步写的陈述草稿，18 条 `theorem`，证明体都是 `sorry` 占位。文件 `Fm15AStmts.lean`，4398 字节，SHA-256 `d103cde0e44e5dc6db340cd2ffcc63cfd8bd2fe23323db9db9e634ec9a5c5761`。

- 已做：在主干 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4` 的 `formal_math` 源码上，本机断网用 `lake env lean` 过了类型检查（Lean 4.36.0，只读包缓存），除 `sorry` 警告外没有其他输出。
- 未做：非作者的反例先行与平凡战术探针。过了那一步才冻结；冻结版另发评论并附摘要。
- 命名空间、文件名与辅助定义是草稿，冻结前可以改。入库时证明进 `formal_math/Chan/Proofs/`。

```lean
module

public import Chan.Defs.Alt.CutChain

@[expose] public section

namespace Chan.Proofs.CutChainBasics

open Chan.Defs.Alt

/-! ## 辅助定义 -/

/-- 一行切点的相邻两点构成的左闭右开块。 -/
def blocksOf {n : Nat} (row : CutChain n) : List (Nat × Nat) :=
  row.marks.zip row.marks.tail

/-- 各行的块依行序拼接。 -/
def allBlocks {n : Nat} (cuts : NestedCuts n) : List (Nat × Nat) :=
  cuts.rows.flatMap blocksOf

/-- 相邻两行里，上一行的每个块至少覆盖下一行的三个块。 -/
def ThreeFold {n : Nat} (cuts : NestedCuts n) : Prop :=
  ∀ p ∈ cuts.rows.zip cuts.rows.tail, ∀ b ∈ blocksOf p.2,
    3 ≤ ((blocksOf p.1).filter (fun c => decide (b.1 ≤ c.1 ∧ c.2 ≤ b.2))).length

/-! ## 单行 -/

theorem blocksOf_length {n : Nat} (row : CutChain n) :
    (blocksOf row).length = row.marks.length - 1 := by sorry

theorem blocksOf_lt {n : Nat} (row : CutChain n) : ∀ b ∈ blocksOf row, b.1 < b.2 := by sorry

theorem blocksOf_bounded {n : Nat} (row : CutChain n) : ∀ b ∈ blocksOf row, b.2 ≤ n := by sorry

theorem blocksOf_pairwise_disjoint {n : Nat} (row : CutChain n) :
    (blocksOf row).Pairwise (fun a b => a.2 ≤ b.1) := by sorry

theorem blocksOf_length_le {n : Nat} (row : CutChain n) : (blocksOf row).length ≤ n := by sorry

theorem blocksOf_unique_cover {n : Nat} (row : CutChain n) (i : Nat) {k k' : Nat}
    {b b' : Nat × Nat} (hk : (blocksOf row)[k]? = some b) (hk' : (blocksOf row)[k']? = some b')
    (hb : b.1 ≤ i ∧ i < b.2) (hb' : b'.1 ≤ i ∧ i < b'.2) : k = k' := by sorry

theorem blocksOf_cover_iff {n : Nat} (row : CutChain n) (i : Nat) :
    (∃ b ∈ blocksOf row, b.1 ≤ i ∧ i < b.2) ↔
      (∃ lo ∈ row.marks.head?, lo ≤ i) ∧ (∃ hi ∈ row.marks.getLast?, i < hi) := by sorry

/-! ## 层状族 -/

theorem nested_trans {n : Nat} (cuts : NestedCuts n) {r s : Nat} {lower upper : CutChain n}
    (hrs : r ≤ s) (hr : cuts.rows[r]? = some lower) (hs : cuts.rows[s]? = some upper) :
    ∀ j ∈ upper.marks, j ∈ lower.marks := by sorry

theorem nestedCuts_laminar {n : Nat} (cuts : NestedCuts n) : Laminar (allBlocks cuts) := by sorry

theorem upper_block_union_of_lower {n : Nat} (cuts : NestedCuts n) {r s : Nat}
    {lower upper : CutChain n} (hrs : r ≤ s) (hr : cuts.rows[r]? = some lower)
    (hs : cuts.rows[s]? = some upper) :
    ∀ c ∈ blocksOf lower, ∀ b ∈ blocksOf upper,
      c.2 ≤ b.1 ∨ b.2 ≤ c.1 ∨ (b.1 ≤ c.1 ∧ c.2 ≤ b.2) := by sorry

/-! ## 多级地址 -/

theorem multiAddress_length {n : Nat} (cuts : NestedCuts n) (i : Fin n) :
    (MultiAddress cuts i).length = cuts.rows.length := by sorry

theorem multiAddress_some_iff {n : Nat} (cuts : NestedCuts n) (i : Fin n) (r k : Nat) :
    (MultiAddress cuts i)[r]? = some (some k) ↔
      ∃ row b, cuts.rows[r]? = some row ∧ (blocksOf row)[k]? = some b ∧
        b.1 ≤ i.val ∧ i.val < b.2 := by sorry

theorem multiAddress_none_iff {n : Nat} (cuts : NestedCuts n) (i : Fin n) (r : Nat) :
    (MultiAddress cuts i)[r]? = some none ↔
      ∃ row, cuts.rows[r]? = some row ∧ ∀ b ∈ blocksOf row, ¬ (b.1 ≤ i.val ∧ i.val < b.2) := by
  sorry

theorem multiAddress_mono {n : Nat} (cuts : NestedCuts n) {i j : Fin n} (hij : i ≤ j)
    {r k k' : Nat} (hi : (MultiAddress cuts i)[r]? = some (some k))
    (hj : (MultiAddress cuts j)[r]? = some (some k')) : k ≤ k' := by sorry

theorem multiAddress_upper_some_imp_lower {n : Nat} (cuts : NestedCuts n) (i : Fin n)
    {r s k : Nat} (hrs : r ≤ s) (hs : (MultiAddress cuts i)[s]? = some (some k)) :
    ∃ k', (MultiAddress cuts i)[r]? = some (some k') := by sorry

/-! ## 块数界 -/

theorem threeFold_blocks_mul_le {n : Nat} (cuts : NestedCuts n) (h3 : ThreeFold cuts)
    {r : Nat} {lower upper : CutChain n} (hr : cuts.rows[r]? = some lower)
    (hs : cuts.rows[r + 1]? = some upper) :
    3 * (blocksOf upper).length ≤ (blocksOf lower).length := by sorry

theorem threeFold_blocks_pow_le {n : Nat} (cuts : NestedCuts n) (h3 : ThreeFold cuts)
    {r : Nat} {row : CutChain n} (hr : cuts.rows[r]? = some row) :
    (blocksOf row).length * 3 ^ r ≤ n := by sorry

theorem threeFold_depth_bound {n : Nat} (cuts : NestedCuts n) (h3 : ThreeFold cuts)
    {r : Nat} {row : CutChain n} (hr : cuts.rows[r]? = some row)
    (hne : blocksOf row ≠ []) : 3 ^ r ≤ n := by sorry

end Chan.Proofs.CutChainBasics
```


https://github.com/Newchanlun/NewChanlun/issues/2593#issuecomment-7483660688
## 冻结陈述清单

本条只冻结甲组（票面第 1 至 3 项）。非作者反例先行（Mac，`gpt-6.2-astra`，`xhigh`）的结论：草稿 18 条可冻结 16 条，须改 2 条，须删 0 条；18 条在界内都没有反例，108 次单战术探针没有一条被一步证完。须改的两条是 `threeFold_blocks_pow_le` 与 `threeFold_depth_bound`：草稿把切点行号当成了深度，而主干的深度 0 是原始段，第 `r` 行切点生成深度 `r + 1` 的块；核验者还指出要补首行条件（最小区别实例：`n = 1`、唯一一行为 `[0,1]`）。主控采用核验者给的两条替换签名，其余 16 条与立项草稿相同。报告：https://github.com/Newchanlun/NewChanlun/blob/0b5b2f9f076f77602354c137caa95d5732191c6b/pre-research/fm-pre-w3-cex-fm15a/REPORT.md 。

### `Fm15AFrozen.lean`

18 条 `theorem`，4588 字节，SHA-256 `9a8b0c107ac562552f0ed3101e5901a0aff0ad7fb14f5bed888fc0c57ce88c84`。

```lean
module

public import Chan.Defs.Alt.CutChain

@[expose] public section

namespace Chan.Proofs.CutChainBasics

open Chan.Defs.Alt

/-! ## 辅助定义 -/

/-- 一行切点的相邻两点构成的左闭右开块。 -/
def blocksOf {n : Nat} (row : CutChain n) : List (Nat × Nat) :=
  row.marks.zip row.marks.tail

/-- 各行的块依行序拼接。 -/
def allBlocks {n : Nat} (cuts : NestedCuts n) : List (Nat × Nat) :=
  cuts.rows.flatMap blocksOf

/-- 相邻两行里，上一行的每个块至少覆盖下一行的三个块。 -/
def ThreeFold {n : Nat} (cuts : NestedCuts n) : Prop :=
  ∀ p ∈ cuts.rows.zip cuts.rows.tail, ∀ b ∈ blocksOf p.2,
    3 ≤ ((blocksOf p.1).filter (fun c => decide (b.1 ≤ c.1 ∧ c.2 ≤ b.2))).length

/-! ## 单行 -/

theorem blocksOf_length {n : Nat} (row : CutChain n) :
    (blocksOf row).length = row.marks.length - 1 := by sorry

theorem blocksOf_lt {n : Nat} (row : CutChain n) : ∀ b ∈ blocksOf row, b.1 < b.2 := by sorry

theorem blocksOf_bounded {n : Nat} (row : CutChain n) : ∀ b ∈ blocksOf row, b.2 ≤ n := by sorry

theorem blocksOf_pairwise_disjoint {n : Nat} (row : CutChain n) :
    (blocksOf row).Pairwise (fun a b => a.2 ≤ b.1) := by sorry

theorem blocksOf_length_le {n : Nat} (row : CutChain n) : (blocksOf row).length ≤ n := by sorry

theorem blocksOf_unique_cover {n : Nat} (row : CutChain n) (i : Nat) {k k' : Nat}
    {b b' : Nat × Nat} (hk : (blocksOf row)[k]? = some b) (hk' : (blocksOf row)[k']? = some b')
    (hb : b.1 ≤ i ∧ i < b.2) (hb' : b'.1 ≤ i ∧ i < b'.2) : k = k' := by sorry

theorem blocksOf_cover_iff {n : Nat} (row : CutChain n) (i : Nat) :
    (∃ b ∈ blocksOf row, b.1 ≤ i ∧ i < b.2) ↔
      (∃ lo ∈ row.marks.head?, lo ≤ i) ∧ (∃ hi ∈ row.marks.getLast?, i < hi) := by sorry

/-! ## 层状族 -/

theorem nested_trans {n : Nat} (cuts : NestedCuts n) {r s : Nat} {lower upper : CutChain n}
    (hrs : r ≤ s) (hr : cuts.rows[r]? = some lower) (hs : cuts.rows[s]? = some upper) :
    ∀ j ∈ upper.marks, j ∈ lower.marks := by sorry

theorem nestedCuts_laminar {n : Nat} (cuts : NestedCuts n) : Laminar (allBlocks cuts) := by sorry

theorem upper_block_union_of_lower {n : Nat} (cuts : NestedCuts n) {r s : Nat}
    {lower upper : CutChain n} (hrs : r ≤ s) (hr : cuts.rows[r]? = some lower)
    (hs : cuts.rows[s]? = some upper) :
    ∀ c ∈ blocksOf lower, ∀ b ∈ blocksOf upper,
      c.2 ≤ b.1 ∨ b.2 ≤ c.1 ∨ (b.1 ≤ c.1 ∧ c.2 ≤ b.2) := by sorry

/-! ## 多级地址 -/

theorem multiAddress_length {n : Nat} (cuts : NestedCuts n) (i : Fin n) :
    (MultiAddress cuts i).length = cuts.rows.length := by sorry

theorem multiAddress_some_iff {n : Nat} (cuts : NestedCuts n) (i : Fin n) (r k : Nat) :
    (MultiAddress cuts i)[r]? = some (some k) ↔
      ∃ row b, cuts.rows[r]? = some row ∧ (blocksOf row)[k]? = some b ∧
        b.1 ≤ i.val ∧ i.val < b.2 := by sorry

theorem multiAddress_none_iff {n : Nat} (cuts : NestedCuts n) (i : Fin n) (r : Nat) :
    (MultiAddress cuts i)[r]? = some none ↔
      ∃ row, cuts.rows[r]? = some row ∧ ∀ b ∈ blocksOf row, ¬ (b.1 ≤ i.val ∧ i.val < b.2) := by
  sorry

theorem multiAddress_mono {n : Nat} (cuts : NestedCuts n) {i j : Fin n} (hij : i ≤ j)
    {r k k' : Nat} (hi : (MultiAddress cuts i)[r]? = some (some k))
    (hj : (MultiAddress cuts j)[r]? = some (some k')) : k ≤ k' := by sorry

theorem multiAddress_upper_some_imp_lower {n : Nat} (cuts : NestedCuts n) (i : Fin n)
    {r s k : Nat} (hrs : r ≤ s) (hs : (MultiAddress cuts i)[s]? = some (some k)) :
    ∃ k', (MultiAddress cuts i)[r]? = some (some k') := by sorry

/-! ## 块数界 -/

theorem threeFold_blocks_mul_le {n : Nat} (cuts : NestedCuts n) (h3 : ThreeFold cuts)
    {r : Nat} {lower upper : CutChain n} (hr : cuts.rows[r]? = some lower)
    (hs : cuts.rows[r + 1]? = some upper) :
    3 * (blocksOf upper).length ≤ (blocksOf lower).length := by sorry

theorem threeFold_blocks_pow_le {n : Nat} (cuts : NestedCuts n)
    (h3 : ThreeFold cuts)
    (h0 : ∀ first ∈ cuts.rows.take 1, ∀ b ∈ blocksOf first, b.1 + 3 ≤ b.2)
    {r : Nat} {row : CutChain n} (hr : cuts.rows[r]? = some row) :
    (blocksOf row).length ≤ n / 3 ^ (r + 1) := by sorry

theorem threeFold_depth_bound {n : Nat} (cuts : NestedCuts n)
    (h3 : ThreeFold cuts)
    (h0 : ∀ first ∈ cuts.rows.take 1, ∀ b ∈ blocksOf first, b.1 + 3 ≤ b.2)
    {r : Nat} {row : CutChain n} (hr : cuts.rows[r]? = some row)
    (hne : blocksOf row ≠ []) : 3 ^ (r + 1) ≤ n := by sorry

end Chan.Proofs.CutChainBasics
```

冻结之后：入库定理的名字、绑定元与类型须与上面逐条一致，只把 `by sorry` 换成证明；可以加 `private` 辅助引理。证不出不改陈述，交不可证报告。


https://github.com/Newchanlun/NewChanlun/issues/2593#issuecomment-7484187828
## 甲组第一级证明的结果与主控的证明后核对

**阶梯读数（甲组，冻结 18 条）**：第一级（Mac，请求的模型是 `gemini-4-neon`，`thought_level` 取 `high`；提供方回报实际运行的是 `gemini-4-neon-high`）第一轮证出 18 条，未证出 0 条。没有定理升到第二级。

**分支**：`proof/fm15-cutchain-basics`，头 `fc6832a517336e4a8a1a00bf6bfdb6d1e3d20206`，基线是主干 `4f151271be6c716cac7cea797d02f02b5a54b4cd`，两个提交，差分是新增 `formal_math/Chan/Proofs/CutChainBasics.lean` 一个文件（669 行）。未开 PR。

**主控在本机核对的事项**（主控是陈述的作者，不是证明的作者）：

- 用脚本把分支文件与冻结文件 `Fm15AFrozen.lean`（SHA-256 `9a8b0c107ac562552f0ed3101e5901a0aff0ad7fb14f5bed888fc0c57ce88c84`）逐条比对：去掉注释、规范化空白后，18 条 `theorem` 的签名（名字到 `:=` 之前）与 3 个 `def` 的全文相同；分支文件另有 20 条 `private theorem`，没有冻结清单以外的公开声明。
- 在分支头的 `formal_math` 源码上，本机断网 `lake build --wfail Chan.Proofs.CutChainBasics` 退出 0（Lean 4.36.0，只读包缓存）。
- 对 18 条定理逐条 `#print axioms`：出现的公理只有 `propext`、`Classical.choice`、`Quot.sound`。
- 在分支文件里检索 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`partial`、`extern`、`set_option`、`#eval`，没有命中。

**作者回报、主控没有复核的事项**：全包 `lake build --wfail` 退出 0（首次高并发时 `ChanExplore.PenBudgetExhaustive` 以 137 退出，限 4 线程重跑通过）；预检输出 `PRECHECK GREEN OK fc6832a517336e4a8a1a00bf6bfdb6d1e3d20206 role=proof`；依赖用只读金源的只读链接（macOS 根卷可用 11 GiB，不足 12 GiB，没有拷独占副本）；任务目录镜像提交 `cea9b981834dc9d3eb66d0020d57120fbe8f7d71`。

**下一步**：七步闸门与非作者独立核验在开 PR 之后做。W3 几张票的证明分支改的是互不相交的新文件，准备合成一张 PR 送核验，少跑几轮闸门与追平后的重验。


https://github.com/Newchanlun/NewChanlun/issues/2593#issuecomment-7484658358
本票的证明分支已与另外三张票的证明分支合成 PR #2600（头 `916353180ee9fe04fc55eadd01e1ed82776edb21`，基线 `cf482eae3b411769f6e7de4813453fdbf59e94ec`），已派非作者独立核验。

https://github.com/Newchanlun/NewChanlun/issues/2593#issuecomment-7486511312
## 乙组立项草稿：Lean 陈述清单（未冻结）

**乙组可以开工的依据**：#2296 冻结输入汇总第 3 条（`F2`）的处置已随 PR #2601 进主干（合入提交 `a4984f9c1204ea7bc6bc12c4c78be0175323e3f0`），FM-10b 主控线程转告台账 B-4 记的是维持现状：`Chan.Defs.Signal.Decomposition.closingDir?` 与 `Chan.Defs.Alt.Seg` 不改。#2296 整票的收尾结论还没有发；本组据台账的这条登记开工。

主控（Claude Fable 5.2）写的陈述草稿，37 条 `theorem` 加一个辅助定义 `Seg.withSource`，证明体都是 `sorry` 占位。文件 `Fm15BStmts.lean`，7134 字节，SHA-256 `3a019aa8598febb0bae084c0cdfe60d56ec9a91b673efca0a159239b5ea78e4d`，在孤立分支 `pack/w3-stmts` 提交 `60640d4439e9c68c918840f6920332b8f30933b4` 的 `pack/w3-stmts/draft/`。

- 已做：在 PR #2600 的头 `c27f31d66244c15e1d5b1242970afff839edd47f` 的 `formal_math` 源码上，本机断网用 `lake env lean` 过了类型检查（Lean 4.36.0，只读包缓存），除 `sorry` 警告外没有其他输出。草稿导入 `Chan.Proofs.SymmetryBasics`（用它的 `embId`、`embComp`、`embDual`、`embUndual`），那个模块在 PR #2600 里，还没有进主干；本组的证明分支要等 PR #2600 合入后再起。
- 未做：非作者的反例先行与平凡战术探针。
- 与票面各项的对应：第 4 项是「段的对偶与换价」「方向交替区间序列」两节；第 5、6 项是「折线」一节（连续三段的公共交等于首末两段之交，以及以端点写的判据）；第 7 项是「来源跨度不影响形态」一节；第 8 项的第二个反例是 `nonzigzag_endpoint_criterion_fails`。第 8 项的第一个反例（偶数段分组破坏方向交替）与主干 `formal_math/ChanTest/Fm10bParity.lean` 的 `O1`、`formal_math/Chan/Proofs/DirectionReadersStructure.lean` 的 `tower_open_close_iff_odd` 同题或相邻，草稿里没有另写，请反例先行一并判断是否直接引用即可。`dualSeg` 的单射主干已有（`formal_math/Chan/Proofs/InterfaceLaws.lean` 的 `dualSeg_inj`），没有另写。

```lean
module

public import Chan.Defs.Alt.Zigzag
public import Chan.Defs.Order.IntervalAlg
public import Chan.Proofs.SymmetryBasics

@[expose] public section

namespace Chan.Proofs.AltBasics

open Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Proofs.SymmetryBasics

universe u v w
variable {P : Type u} {Q : Type v} {R : Type w} [LinearOrder P] [LinearOrder Q] [LinearOrder R]

/-! ## 辅助定义 -/

/-- 只改来源跨度，其余字段不动。 -/
def Seg.withSource (s : Seg P) (sp : Span) : Seg P :=
  ⟨s.dir, s.range, sp, s.entry, s.exit, s.entryInside, s.exitInside⟩

/-! ## 方向与来源跨度 -/

theorem dir_flip_flip (d : Dir) : d.flip.flip = d := by sorry

theorem dir_flip_ne (d : Dir) : d.flip ≠ d := by sorry

theorem dir_ne_iff_eq_flip (a b : Dir) : a ≠ b ↔ a = b.flip := by sorry

theorem span_join_comm (a b : Span) : a.join b = b.join a := by sorry

theorem span_join_self (a : Span) : a.join a = a := by sorry

theorem span_join_covers (a b : Span) :
    (a.join b).first ≤ a.first ∧ a.last ≤ (a.join b).last ∧
      (a.join b).first ≤ b.first ∧ b.last ≤ (a.join b).last := by sorry

/-! ## 段的对偶与换价 -/

theorem dualSeg_dualSeg (s : Seg P) : Seg.mapEmb embUndual (dualSeg (dualSeg s)) = s := by sorry

theorem dualSeg_priceDir? (s : Seg P) :
    (dualSeg s).priceDir? = s.priceDir?.map Dir.flip := by sorry

theorem seg_mapEmb_priceDir? (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).priceDir? = s.priceDir? := by sorry

theorem seg_mapEmb_id (s : Seg P) : Seg.mapEmb embId s = s := by sorry

theorem seg_mapEmb_comp (g : OrderEmb Q R) (f : OrderEmb P Q) (s : Seg P) :
    Seg.mapEmb (embComp g f) s = Seg.mapEmb g (Seg.mapEmb f s) := by sorry

theorem seg_mapEmb_dualSeg (f : OrderEmb P Q) (s : Seg P) :
    dualSeg (Seg.mapEmb f s) = Seg.mapEmb (embDual f) (dualSeg s) := by sorry

theorem dualSeg_zigStart (s : Seg P) :
    (dualSeg s).zigStart = OrderDual.toDual s.zigStart := by sorry

theorem dualSeg_zigEnd (s : Seg P) :
    (dualSeg s).zigEnd = OrderDual.toDual s.zigEnd := by sorry

theorem seg_mapEmb_zigStart (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).zigStart = f.apply s.zigStart := by sorry

theorem seg_mapEmb_zigEnd (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).zigEnd = f.apply s.zigEnd := by sorry

/-! ## 方向交替区间序列 -/

theorem altSeq_ext {a b : AltSeq P} (h : a.items = b.items) : a = b := by sorry

theorem dualAltSeq_length (s : AltSeq P) :
    (dualAltSeq s).items.length = s.items.length := by sorry

theorem altSeq_mapEmb_length (f : OrderEmb P Q) (s : AltSeq P) :
    (AltSeq.mapEmb f s).items.length = s.items.length := by sorry

theorem dualAltSeq_dualAltSeq (s : AltSeq P) :
    AltSeq.mapEmb embUndual (dualAltSeq (dualAltSeq s)) = s := by sorry

theorem altSeq_mapEmb_dualAltSeq (f : OrderEmb P Q) (s : AltSeq P) :
    dualAltSeq (AltSeq.mapEmb f s) = AltSeq.mapEmb (embDual f) (dualAltSeq s) := by sorry

/-- 相邻两段方向相反。 -/
theorem altSeq_adjacent_dir (s : AltSeq P) {i : Nat} {a b : Seg P}
    (ha : s.items[i]? = some a) (hb : s.items[i + 1]? = some b) : b.dir = a.dir.flip := by
  sorry

/-- 两个位置上的段同向，当且仅当两个下标的奇偶相同。 -/
theorem altSeq_dir_eq_iff_parity (s : AltSeq P) {i j : Nat} {a b : Seg P}
    (ha : s.items[i]? = some a) (hb : s.items[j]? = some b) :
    a.dir = b.dir ↔ i % 2 = j % 2 := by sorry

/-! ## 来源跨度不影响形态 -/

theorem withSource_dir (s : Seg P) (sp : Span) : (Seg.withSource s sp).dir = s.dir := by sorry

theorem withSource_range (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).range = s.range := by sorry

theorem withSource_priceDir? (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).priceDir? = s.priceDir? := by sorry

theorem withSource_zig (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).zigStart = s.zigStart ∧ (Seg.withSource s sp).zigEnd = s.zigEnd := by
  sorry

/-- 逐段改写来源跨度之后，相邻反向关系不变。 -/
theorem withSource_alternating (xs : List (Seg P)) (f : Seg P → Span)
    (h : xs.IsChain (fun a b => a.dir ≠ b.dir)) :
    (xs.map fun s => Seg.withSource s (f s)).IsChain (fun a b => a.dir ≠ b.dir) := by sorry

/-- 逐段改写来源跨度之后，相邻两段的共端关系不变。 -/
theorem withSource_joined (xs : List (Seg P)) (f : Seg P → Span)
    (h : ∀ p ∈ xs.zip xs.tail, p.1.zigEnd = p.2.zigStart) :
    ∀ p ∈ (xs.map fun s => Seg.withSource s (f s)).zip
        (xs.map fun s => Seg.withSource s (f s)).tail, p.1.zigEnd = p.2.zigStart := by sorry

/-! ## 折线 -/

theorem zigStart_mem_range (s : Seg P) :
    s.range.lo ≤ s.zigStart ∧ s.zigStart ≤ s.range.hi := by sorry

theorem zigEnd_mem_range (s : Seg P) :
    s.range.lo ≤ s.zigEnd ∧ s.zigEnd ≤ s.range.hi := by sorry

/-- 折线上相邻两段的值域重叠。 -/
theorem zigzag_adjacent_overlaps (z : Zigzag P) {i : Nat} {a b : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b) :
    overlaps a.range b.range := by sorry

/-- 折线上连续三段的公共交的两端，等于首末两段之交的两端。 -/
theorem zigzag_triple_bounds (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) :
    max (max a.range.lo b.range.lo) c.range.lo = max a.range.lo c.range.lo ∧
      min (min a.range.hi b.range.hi) c.range.hi = min a.range.hi c.range.hi := by sorry

/-- 折线上连续三段有公共交，当且仅当首末两段重叠。 -/
theorem zigzag_triple_overlaps_iff (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) :
    overlapsList a.range [b.range, c.range] ↔ overlaps a.range c.range := by sorry

/-- 折线上以向上段起头的连续三段有公共交，当且仅当第三段的高点不低于第一段的低点。 -/
theorem zigzag_triple_overlaps_iff_up (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) (hup : a.dir = .up) :
    overlapsList a.range [b.range, c.range] ↔ a.range.lo ≤ c.range.hi := by sorry

/-- 折线上以向下段起头的连续三段有公共交，当且仅当第三段的低点不高于第一段的高点。 -/
theorem zigzag_triple_overlaps_iff_down (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) (hdown : a.dir = .down) :
    overlapsList a.range [b.range, c.range] ↔ c.range.lo ≤ a.range.hi := by sorry

/-- 端点不是极值的方向交替序列上，上面的端点判据失效：存在以向上段起头的三段，
第三段的高点不低于第一段的低点，三段却没有公共交。 -/
theorem nonzigzag_endpoint_criterion_fails :
    ∃ s : AltSeq Nat, ∃ a b c : Seg Nat, s.items = [a, b, c] ∧ a.dir = .up ∧
      a.range.lo ≤ c.range.hi ∧ ¬ overlapsList a.range [b.range, c.range] := by sorry

end Chan.Proofs.AltBasics
```


https://github.com/Newchanlun/NewChanlun/issues/2593#issuecomment-7487296377
## 乙组冻结陈述清单

非作者反例先行（Mac，`gpt-6.2-astra`，`xhigh`）的结论：草稿 37 条可冻结 36 条，须改 1 条，须删 0 条。核验者报告检查了 247,881 条长度 0 至 4 的交替序列、158,494 个有效折线三段窗口，没有反例；222 次单战术探针里 7 条被一步证完，核验者判断它们是计算律或投影相等，前提都可满足。报告：https://github.com/Newchanlun/NewChanlun/blob/06811f91b5ddecaaca4a298e5ea6add526d91378/pre-research/fm-pre-w3-cex-fm15b/REPORT.md 。

**须改的一条**：`nonzigzag_endpoint_criterion_fails`。草稿的写法允许取三个单点段作见证，那样两个接缝都断开、端价都是极值，没有检验票面说的判据。采用核验者的替换：三段的入口价与出口价首尾相接，第一段的入口价严格落在值域内部，三段有公共交而第三段的出口价低于第一段的入口价（判据漏报）；核验者给的见证与证明一并采用。

**核验者建议补的三条，已补进清单**：

- `zigzag_canSeed_iff`、`zigzag_thirdEvent_iff`：票面第 5 项原话含「中枢与第三类事件」，草稿只写了重叠一层。核验者给了这两条把折线接到 `Chan.Defs.Center.CanSeedCenter` 与局部第三类事件的陈述，并报告另查了 4,458 次成核比较、18,760 次局部事件比较，结果一致。完整 `window?` 的延伸与正式 `thirdAt` 的定位不在本票，留给 FM-20。
- `reindex_source_chronology_and_shape`：核验者指出草稿的 `withSource_*` 允许任意改写来源跨度，可以把来源次序颠倒，所以只表达了「形态不读来源」，没有表达「只依赖先后次序」。补的这一条用同一个严格保序映射重标来源下标，结论是先后关系不变且满足主干的 `Chan.Proofs.RealEndpoints.SameDirRange`。

**核验者对票面第 8 项第一个反例的判断**：直接引用主干 `ChanTest.Fm10bParity.O1`（上层交替当且仅当非末块长为奇数），不另立定理；`Chan.Proofs.DirectionReadersStructure.tower_open_close_iff_odd` 讲的是同一块的起笔与收笔，不是这件事。

**核验者指出的可引用主干定理**：`dir_flip_flip` 可引用 `Chan.Proofs.DirectionReadersStructure.dir_flip_flip`，`dualSeg_priceDir?` 可引用 `Chan.Proofs.RealEndpoints.priceDir?_dualSeg`；`seg_mapEmb_priceDir?` 不能直接引用 `Chan.Proofs.RealEndpoints.priceDir?_mapEmb`（后者要求两个价格类型同宇宙层）。入库时照此处理。

冻结文件 `pack/w3-stmts/Fm15BFrozen.lean`，在孤立分支 `pack/w3-stmts` 的提交 `001d2985c4de6d286b0748c7f168b2dc66272588`。40 条 `theorem`，9866 字节，SHA-256 `30b6217014c9e82e969e0062aac2a3c647a2b2f2432fe1261ef29f548edc27f0`。主控在 PR #2600 的头 `c27f31d66244c15e1d5b1242970afff839edd47f` 的源码上本机过了类型检查。它导入 PR #2600 里的 `Chan.Proofs.SymmetryBasics`，证明分支等 PR #2600 合入后再起。

```lean
module

public import Chan.Defs.Alt.Zigzag
public import Chan.Defs.Order.IntervalAlg
public import Chan.Proofs.SymmetryBasics
public import Chan.Proofs.RealEndpoints

@[expose] public section

namespace Chan.Proofs.AltBasics

open Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Proofs.SymmetryBasics

universe u v w
variable {P : Type u} {Q : Type v} {R : Type w} [LinearOrder P] [LinearOrder Q] [LinearOrder R]

/-! ## 辅助定义 -/

/-- 只改来源跨度，其余字段不动。 -/
def Seg.withSource (s : Seg P) (sp : Span) : Seg P :=
  ⟨s.dir, s.range, sp, s.entry, s.exit, s.entryInside, s.exitInside⟩

/-! ## 方向与来源跨度 -/

theorem dir_flip_flip (d : Dir) : d.flip.flip = d := by sorry

theorem dir_flip_ne (d : Dir) : d.flip ≠ d := by sorry

theorem dir_ne_iff_eq_flip (a b : Dir) : a ≠ b ↔ a = b.flip := by sorry

theorem span_join_comm (a b : Span) : a.join b = b.join a := by sorry

theorem span_join_self (a : Span) : a.join a = a := by sorry

theorem span_join_covers (a b : Span) :
    (a.join b).first ≤ a.first ∧ a.last ≤ (a.join b).last ∧
      (a.join b).first ≤ b.first ∧ b.last ≤ (a.join b).last := by sorry

/-! ## 段的对偶与换价 -/

theorem dualSeg_dualSeg (s : Seg P) : Seg.mapEmb embUndual (dualSeg (dualSeg s)) = s := by sorry

theorem dualSeg_priceDir? (s : Seg P) :
    (dualSeg s).priceDir? = s.priceDir?.map Dir.flip := by sorry

theorem seg_mapEmb_priceDir? (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).priceDir? = s.priceDir? := by sorry

theorem seg_mapEmb_id (s : Seg P) : Seg.mapEmb embId s = s := by sorry

theorem seg_mapEmb_comp (g : OrderEmb Q R) (f : OrderEmb P Q) (s : Seg P) :
    Seg.mapEmb (embComp g f) s = Seg.mapEmb g (Seg.mapEmb f s) := by sorry

theorem seg_mapEmb_dualSeg (f : OrderEmb P Q) (s : Seg P) :
    dualSeg (Seg.mapEmb f s) = Seg.mapEmb (embDual f) (dualSeg s) := by sorry

theorem dualSeg_zigStart (s : Seg P) :
    (dualSeg s).zigStart = OrderDual.toDual s.zigStart := by sorry

theorem dualSeg_zigEnd (s : Seg P) :
    (dualSeg s).zigEnd = OrderDual.toDual s.zigEnd := by sorry

theorem seg_mapEmb_zigStart (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).zigStart = f.apply s.zigStart := by sorry

theorem seg_mapEmb_zigEnd (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).zigEnd = f.apply s.zigEnd := by sorry

/-! ## 方向交替区间序列 -/

theorem altSeq_ext {a b : AltSeq P} (h : a.items = b.items) : a = b := by sorry

theorem dualAltSeq_length (s : AltSeq P) :
    (dualAltSeq s).items.length = s.items.length := by sorry

theorem altSeq_mapEmb_length (f : OrderEmb P Q) (s : AltSeq P) :
    (AltSeq.mapEmb f s).items.length = s.items.length := by sorry

theorem dualAltSeq_dualAltSeq (s : AltSeq P) :
    AltSeq.mapEmb embUndual (dualAltSeq (dualAltSeq s)) = s := by sorry

theorem altSeq_mapEmb_dualAltSeq (f : OrderEmb P Q) (s : AltSeq P) :
    dualAltSeq (AltSeq.mapEmb f s) = AltSeq.mapEmb (embDual f) (dualAltSeq s) := by sorry

/-- 相邻两段方向相反。 -/
theorem altSeq_adjacent_dir (s : AltSeq P) {i : Nat} {a b : Seg P}
    (ha : s.items[i]? = some a) (hb : s.items[i + 1]? = some b) : b.dir = a.dir.flip := by
  sorry

/-- 两个位置上的段同向，当且仅当两个下标的奇偶相同。 -/
theorem altSeq_dir_eq_iff_parity (s : AltSeq P) {i j : Nat} {a b : Seg P}
    (ha : s.items[i]? = some a) (hb : s.items[j]? = some b) :
    a.dir = b.dir ↔ i % 2 = j % 2 := by sorry

/-! ## 来源跨度不影响形态 -/

theorem withSource_dir (s : Seg P) (sp : Span) : (Seg.withSource s sp).dir = s.dir := by sorry

theorem withSource_range (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).range = s.range := by sorry

theorem withSource_priceDir? (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).priceDir? = s.priceDir? := by sorry

theorem withSource_zig (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).zigStart = s.zigStart ∧ (Seg.withSource s sp).zigEnd = s.zigEnd := by
  sorry

/-- 逐段改写来源跨度之后，相邻反向关系不变。 -/
theorem withSource_alternating (xs : List (Seg P)) (f : Seg P → Span)
    (h : xs.IsChain (fun a b => a.dir ≠ b.dir)) :
    (xs.map fun s => Seg.withSource s (f s)).IsChain (fun a b => a.dir ≠ b.dir) := by sorry

/-- 逐段改写来源跨度之后，相邻两段的共端关系不变。 -/
theorem withSource_joined (xs : List (Seg P)) (f : Seg P → Span)
    (h : ∀ p ∈ xs.zip xs.tail, p.1.zigEnd = p.2.zigStart) :
    ∀ p ∈ (xs.map fun s => Seg.withSource s (f s)).zip
        (xs.map fun s => Seg.withSource s (f s)).tail, p.1.zigEnd = p.2.zigStart := by sorry

/-! ## 折线 -/

theorem zigStart_mem_range (s : Seg P) :
    s.range.lo ≤ s.zigStart ∧ s.zigStart ≤ s.range.hi := by sorry

theorem zigEnd_mem_range (s : Seg P) :
    s.range.lo ≤ s.zigEnd ∧ s.zigEnd ≤ s.range.hi := by sorry

/-- 折线上相邻两段的值域重叠。 -/
theorem zigzag_adjacent_overlaps (z : Zigzag P) {i : Nat} {a b : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b) :
    overlaps a.range b.range := by sorry

/-- 折线上连续三段的公共交的两端，等于首末两段之交的两端。 -/
theorem zigzag_triple_bounds (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) :
    max (max a.range.lo b.range.lo) c.range.lo = max a.range.lo c.range.lo ∧
      min (min a.range.hi b.range.hi) c.range.hi = min a.range.hi c.range.hi := by sorry

/-- 折线上连续三段有公共交，当且仅当首末两段重叠。 -/
theorem zigzag_triple_overlaps_iff (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) :
    overlapsList a.range [b.range, c.range] ↔ overlaps a.range c.range := by sorry

/-- 折线上以向上段起头的连续三段有公共交，当且仅当第三段的高点不低于第一段的低点。 -/
theorem zigzag_triple_overlaps_iff_up (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) (hup : a.dir = .up) :
    overlapsList a.range [b.range, c.range] ↔ a.range.lo ≤ c.range.hi := by sorry

/-- 折线上以向下段起头的连续三段有公共交，当且仅当第三段的低点不高于第一段的高点。 -/
theorem zigzag_triple_overlaps_iff_down (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) (hdown : a.dir = .down) :
    overlapsList a.range [b.range, c.range] ↔ c.range.lo ≤ a.range.hi := by sorry

/-- 造一个自然数价格的段：方向 `d`，值域 `[l, h]`，入口价 `x`，出口价 `y`，来源跨度 `[0, 0]`。 -/
private def step (d : Dir) (l h x y : Nat)
    (hx : l ≤ x ∧ x ≤ h := by decide)
    (hy : l ≤ y ∧ y ≤ h := by decide) : Seg Nat :=
  ⟨d, ⟨l, h, hx.1.trans hx.2⟩, ⟨0, 0, by decide⟩, x, y, hx, hy⟩

/-- 端价不是值域极值的方向交替序列上，按端价读的判据会漏报：存在以向上段起头的三段，
入口价与出口价首尾相接，第一段的入口价严格落在它的值域内部，按 `zigStart`、`zigEnd` 读的两个接缝至少有一个不相接，
三段有公共交，而第三段的出口价低于第一段的入口价。 -/
theorem nonzigzag_endpoint_criterion_fails :
    ∃ (s : AltSeq Nat) (a b c : Seg Nat),
      s.items = [a,b,c] ∧ a.dir = .up ∧
      a.exit = b.entry ∧ b.exit = c.entry ∧
      a.entry < a.exit ∧ b.exit < b.entry ∧ c.entry < c.exit ∧
      a.range.lo < a.entry ∧ a.entry < a.range.hi ∧
      (a.zigEnd ≠ b.zigStart ∨ b.zigEnd ≠ c.zigStart) ∧
      overlapsList a.range [b.range,c.range] ∧ c.exit < a.entry := by
  let a := step .up 1 3 2 3
  let b := step .down 0 4 3 0
  let c := step .up 0 1 0 1
  exact ⟨⟨[a,b,c], by decide⟩, a, b, c, by decide⟩

/-! ## 折线上的成核与局部第三类事件 -/

/-- 折线上第 `i` 段起的三段可以成核，当且仅当第 `i` 段与第 `i + 2` 段存在，
且向上起头时第一段的起点不高于第三段的终点，向下起头时第三段的终点不高于第一段的起点。 -/
theorem zigzag_canSeed_iff (z : Zigzag P) (i : Nat) :
    Chan.Defs.Center.CanSeedCenter z.toAltSeq.items i = true ↔
      ∃ a c : Seg P, z.val.items[i]? = some a ∧ z.val.items[i+2]? = some c ∧
        (if a.dir = .up then a.zigStart ≤ c.zigEnd
         else c.zigEnd ≤ a.zigStart) := by sorry

/-- 折线上相邻两段 `a`、`b` 相对中枢 `w` 的局部第三类事件：
买侧当且仅当 `b` 向下且 `b` 的终点严格高于核的上沿；卖侧当且仅当 `b` 向上且 `b` 的终点严格低于核的下沿。 -/
theorem zigzag_thirdEvent_iff (z : Zigzag P) (w : Chan.Defs.Center P)
    {i : Nat} {a b : Seg P}
    (ha : z.toAltSeq.items[i]? = some a)
    (hb : z.toAltSeq.items[i+1]? = some b) :
    (w.thirdBuyEvent a b ↔ b.dir = .down ∧ w.core.hi < b.zigEnd) ∧
    (w.thirdSellEvent a b ↔ b.dir = .up ∧ b.zigEnd < w.core.lo) := by sorry

/-! ## 来源下标的保序重标 -/

/-- 用同一个严格保序映射重标各段来源跨度的两端：来源的先后关系不变，
且重标后的段表与原段表满足 `Chan.Proofs.RealEndpoints.SameDirRange`。 -/
theorem reindex_source_chronology_and_shape
    (xs : List (Seg P)) (ρ : Nat ↪o Nat) :
    let ys := xs.map (fun s => Seg.withSource s
      ⟨ρ s.source.first, ρ s.source.last, ρ.monotone s.source.ordered⟩)
    (ys.Pairwise (fun a b => a.source.last ≤ b.source.first) ↔
     xs.Pairwise (fun a b => a.source.last ≤ b.source.first)) ∧
    Chan.Proofs.RealEndpoints.SameDirRange ys xs := by sorry

end Chan.Proofs.AltBasics
```

冻结之后：入库定理的名字、绑定元与类型须与上面逐条一致，只把 `by sorry` 换成证明；可以加 `private` 辅助引理。证不出不改陈述，交不可证报告。


https://github.com/Newchanlun/NewChanlun/issues/2593#issuecomment-7487605355
## PR #2600 已合入

- 合入提交（squash）：`703d9e2c18c6b604016e41f6fcc149f0f4abe38e`，已在 `origin/main` 的历史里；PR 读回 `state=MERGED`、`mergedAt=2026-12-07T15:45:53Z`、`baseRefName=main`。合入命令带 `--match-head-commit cd9e89935693e3babb67f89b83fc11cb8a7240bd`。
- 合入所依据的非作者独立核验：https://github.com/Newchanlun/NewChanlun/pull/2600#issuecomment-7487382992 （`PASS`，绑定头 `cd9e89935693e3babb67f89b83fc11cb8a7240bd`、基线 `cbad303db76b8496c8764e51ff1494ce2008c9f9`、`patch-id` `3a3d853a82e213ee043517163842a48082b2e613`）。合入时主干仍是该基线；该头上 `ci-ok`（check-run `146754229745`）与 `DevSkim`（check-run `146753817543`）都由 App `15368` 给出 `completed/success`。
- 这张 PR 先后派了六轮非作者核验，PR 上有五条核验记录：前两轮 `BLOCK`（文档串四处与正文三句的措辞），第三轮 `PASS`；之后因主干前进追平三次，各派一轮独立重验，其中第一次追平的那一轮在出结论前因主干再次前进被取消，后两轮都是 `PASS`。
- 合入提交的 `formal_math` 子树的树对象与核验过的头相同（`08198de01555ab55c0d752f1de53976de5fb4a65`）。

本票甲组的定理已在主干。乙组的冻结清单见上一条评论，证明分支从含本次合入的主干起。



https://github.com/Newchanlun/NewChanlun/issues/2593#issuecomment-7488097279
## 乙组第一级证明的结果与主控的证明后核对

**阶梯读数（乙组，冻结 40 条）**：第一级（Mac，请求的模型是 `gemini-4-neon`，`thought_level` 取 `high`；提供方回报实际运行的是 `gemini-4-neon-high`）证出 40 条，未证出 0 条。其中 `nonzigzag_endpoint_criterion_fails` 是照抄冻结文件里已带的证明，不计入读数；其余 39 条按作者的逐条表 38 条第一轮证出，1 条第二轮证出（`altSeq_dir_eq_iff_parity`）。没有定理升到第二级。

**分支**：`proof/fm15-alt-basics`，头 `cb0ec6e42f9bed5ec8bceda162e27bd080325c53`，基线是主干 `703d9e2c18c6b604016e41f6fcc149f0f4abe38e`，三个提交，差分是新增 `formal_math/Chan/Proofs/AltBasics.lean` 一个文件（472 行）。未开 PR。

**主控在本机核对的事项**（主控起草了其中 36 条陈述并冻结清单，没有编写入库证明）：

- 用脚本把分支文件与冻结文件 `Fm15BFrozen.lean`（SHA-256 `30b6217014c9e82e969e0062aac2a3c647a2b2f2432fe1261ef29f548edc27f0`）逐条比对：去掉注释、规范化空白后，40 条 `theorem` 的签名（名字到 `:=` 之前）、公开辅助定义 `Seg.withSource` 与 `private def step` 的全文相同；分支文件另有 2 条 `private theorem`，没有冻结清单以外的公开声明。
- 在分支头的 `formal_math` 源码上，本机断网 `lake build --wfail Chan.Proofs.AltBasics` 退出 0（Lean 4.36.0，只读包缓存）。
- 对 40 条定理逐条 `#print axioms`：3 条不依赖任何公理，其余出现的公理只有 `propext`、`Classical.choice`、`Quot.sound`。
- 在分支文件里检索 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`partial`、`extern`、`set_option`、`#eval`，没有命中。

**作者回报、主控没有复核的事项**：全包 `lake build --wfail` 退出 0（`LEAN_NUM_THREADS=4`）；`dualSeg_priceDir?` 的证明体引用主干 `Chan.Proofs.RealEndpoints.priceDir?_dualSeg`；`dir_flip_flip` 没有引用主干 `Chan.Proofs.DirectionReadersStructure.dir_flip_flip`，作者的理由是为一条一行的定理导入那个模块会拉进较重的依赖，选择自证；依赖用只读金源的只读绑定；任务目录镜像提交 `e4de135517bb432740d42bfd49b35aeaf95aef1c`。

**待核验者裁量的一点**：`dir_flip_flip` 与主干已有定理同题而没有引用。合成 PR 送核验时照实写明，由核验按「与主干同题须引用」一条判；判阻断就改成引用。

**下一步**：与 #2596 第一组的证明分支合成 W3 的第二张证明 PR，排在入锁 PR #2607 之后送核验。


https://github.com/Newchanlun/NewChanlun/issues/2593#issuecomment-7494186890
乙组的证明分支已与另外三条证明分支合成 PR #2617（分支 `proof/fm-w3-foundation-batch2`，头 `7171ee197302ab0a101903ffd29b2ff4ec73a53e`，基线 `47b8cdd626e3e3ed93d7ceff7c1cb5e697da7295`），已送非作者独立核验。

https://github.com/Newchanlun/NewChanlun/issues/2593#issuecomment-7496869503
## PR #2617 已合入

PR #2617（W3 第二批证明，八个新文件，93 条公开定理）已合入主干，squash 提交 `dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7`（2026-12-07T21:35:13Z）。主控读回：PR 状态 `MERGED`，基线分支 `main`；`git fetch` 后 `origin/main` 的头就是这个提交，`git diff --stat fa9999e3f319e75ba7956ab8e1396d678a97f0e4 dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7` 是 8 个文件 10158 行新增，`formal_math` 子树的树对象是 `1bbcfd433405168e0e75740bff0a38ccd597fd22`，与独立核验绑定的头上相同。

经过：第一轮非作者独立核验 `BLOCK`（14 处文档串与 2 处正文，https://github.com/Newchanlun/NewChanlun/pull/2617#issuecomment-7495082551 ），照替换清单返修；第二轮 `PASS`（https://github.com/Newchanlun/NewChanlun/pull/2617#issuecomment-7496147747 ，绑定头 `d57c5b1a75fd9c688ab190a99a02995319bc9077`、基线 `42ffbe3f4d9b96bcb28611cf54d8e13734683e5d`）；之后主干进了 PR #2615，主控按 `shipping.md` 现行条款方向 A 做机械重绑定（https://github.com/Newchanlun/NewChanlun/pull/2617#issuecomment-7496851174 ），合入头 `ed7c3de40132e1849169253e815ece6bcf7fbf2a`，其上 `ci-ok`、`DevSkim`、`formal-math-pr` 均通过。

入库文件与对应的票：`Chan/Proofs/AltBasics.lean`（#2593 乙组，39 条公开定理，`dir_flip_flip` 为文件内私有引理）；`Chan/Proofs/SmallModelSegs.lean`（#2592 乙组，3 条）；`Chan/Proofs/PenStateMachine.lean`、`ChanTest/PenStateMachineWitnesses.lean`、`ChanTest/PenTransitionCounterexamples.lean`（#2596 第一组，14 条加 9 条见证）；`Chan/Proofs/RhythmBasics.lean`、`Chan/Proofs/RhythmBlindDraft.lean`、`ChanTest/RhythmWitnesses.lean`（#2596 第二、三组，17 条加 7 条等价定理加 4 条见证）。


https://github.com/Newchanlun/NewChanlun/issues/2593#issuecomment-7497203330
## 结论：待证清单逐项对账（FM-15）

记录人：W3 主控（Claude Fable 5.2）。下列定理都在主干 `dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7`。甲组在 `Chan.Proofs.CutChainBasics` 下（PR #2600），乙组在 `Chan.Proofs.AltBasics` 下（PR #2617）。

| 待证清单 | 结论 | 入库声明 |
|---|---|---|
| 1. 切点链诱导层状族 | 定理 | `Chan.Proofs.CutChainBasics.nestedCuts_laminar`；另有 `nested_trans`、`upper_block_union_of_lower` |
| 2. 多级地址唯一 | 定理 | `Chan.Proofs.CutChainBasics.blocksOf_unique_cover`（同一行里覆盖同一位置的块至多一个）、`multiAddress_some_iff`、`multiAddress_none_iff`；另有 `multiAddress_length`、`multiAddress_mono`、`multiAddress_upper_some_imp_lower` |
| 3. 每块至少三段时的块数界 | 定理，陈述比票面多一个前提 | `Chan.Proofs.CutChainBasics.threeFold_blocks_mul_le`、`threeFold_blocks_pow_le`、`threeFold_depth_bound`。第 `r` 行切点生成的是深度 `r + 1` 的块，所以指数是 `r + 1`，并且要加「首行每块至少跨三段」的前提；这两处改动出自非作者的反例先行 |
| 4. `dualSeg`、`dualAltSeq` 是对合；`AltSeq.mapEmb` 与 `dualAltSeq` 保持长度与相邻反向关系 | 定理 | `Chan.Proofs.AltBasics.dualSeg_dualSeg`、`dualAltSeq_dualAltSeq`、`dualAltSeq_length`、`altSeq_mapEmb_length`。相邻反向：`altSeq_adjacent_dir` 对任意方向交替序列成立，`AltSeq.mapEmb` 与 `dualAltSeq` 的结果仍是方向交替序列，所以对它们也成立；另有 `altSeq_dir_eq_iff_parity` |
| 5. 折线上按端点写的判据与按区间写的主干判据一致（重叠、中枢、第三类事件） | 定理 | 重叠：`Chan.Proofs.AltBasics.zigzag_adjacent_overlaps`、`zigzag_triple_overlaps_iff_up`、`zigzag_triple_overlaps_iff_down`。成核：`zigzag_canSeed_iff`。局部第三类事件：`zigzag_thirdEvent_iff`。完整 `window?` 的延伸与正式 `thirdAt` 的定位不在本票，留给 FM-20 |
| 6. 折线上三段之交等于首末两段之交 | 定理 | `Chan.Proofs.AltBasics.zigzag_triple_bounds`（三段下端点的最大值等于首末两段下端点的最大值，上端点的最小值同理，不要求三段有公共点）、`zigzag_triple_overlaps_iff`（三段有公共交当且仅当首末两段重叠） |
| 7. 形态谓词不依赖来源跨度的具体数值，只依赖先后次序 | 定理 | 不依赖数值：`Chan.Proofs.AltBasics.withSource_dir`、`withSource_range`、`withSource_priceDir?`、`withSource_zig`、`withSource_alternating`、`withSource_joined`。只依赖先后次序：`reindex_source_chronology_and_shape` |
| 8. 反例：偶数段分组破坏方向交替；端点不是极值时折线判据失效 | 引用主干加内核见证 | 第一个反例见 `ChanTest.SameLevelSearchLeadWitnesses.witness_odd_lead_nonfinal_upper_same_dir7`：七段交替折线按切点 `[0,4,7]` 以首段方向粗化后，上层两段均向下。一般判据见 `ChanTest.Fm10bParity.O1`：在底层方向交替、以首段方向粗化时，上层交替当且仅当每个非末块都是奇数长。第二个：`Chan.Proofs.AltBasics.nonzigzag_endpoint_criterion_fails` |

没有未决项，没有不可证报告。阶梯读数：甲组冻结 18 条，第一级证出 18 条；乙组冻结 40 条，1 条照抄冻结文件里的证明不计读数，其余 39 条第一级证出 39 条。乙组冻结的方向翻转两次还原律以文件内私有引理入库，独立核验已放行；外部可引用的同题定理是 `Chan.Proofs.DirectionReadersStructure.dir_flip_flip`。本票的证明 PR 不改台账。需要更新 `formalization.yaml` 或 `HISTORY.md` 的登记，由 `decl` 角色在 FM-12 至 FM-15 四票的收尾 PR 中合批处理。

**核对与附记**：本评论的草稿经非作者核对（Mac，`gpt-6.2-astra`，`xhigh`；报告与证据在 https://github.com/Newchanlun/NewChanlun/tree/06aa3d117bdaedb511efeb670ada4a20daa71383/pre-research/fm-pre-w3-close-check ）。核对者在主干 `dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7` 上对表内声明逐个 `#check`、读签名核对了每一项；它对草稿给的结论是 `BLOCK`，阻断的是草稿里的措辞，不涉及主干证明。上文已照它给的逐句替换清单改过，替换句用的是它的原文。本票在 W3 的台账收尾 PR 合入后关闭。


https://github.com/Newchanlun/NewChanlun/issues/2593#issuecomment-7500750665
关票（2026-12-08）。待证清单的逐项对账见本票上一条结论评论（经非作者核对后发布）。票面验收末条说的台账登记已随 W3 的 `decl` 收尾 PR #2620 进主干（合入提交 `a6d35343b5f2b951467e40bd0edb765ee8e93712`，登记的是台账 B-7 与 B-27；本票的证明没有另外的台账改动）。W3 五张票的阶梯读数汇总发在 #2596。记录人：W3 主控（Claude Fable 5.2）。
