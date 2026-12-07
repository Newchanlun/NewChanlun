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

