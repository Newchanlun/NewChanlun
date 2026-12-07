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
