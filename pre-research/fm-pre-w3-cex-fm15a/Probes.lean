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


set_option Elab.async false

example {n : Nat} (row : CutChain n) :
    (blocksOf row).length = row.marks.length - 1 := by
  rfl

example {n : Nat} (row : CutChain n) :
    (blocksOf row).length = row.marks.length - 1 := by
  decide

example {n : Nat} (row : CutChain n) :
    (blocksOf row).length = row.marks.length - 1 := by
  simp

example {n : Nat} (row : CutChain n) :
    (blocksOf row).length = row.marks.length - 1 := by
  omega

example {n : Nat} (row : CutChain n) :
    (blocksOf row).length = row.marks.length - 1 := by
  grind

example {n : Nat} (row : CutChain n) :
    (blocksOf row).length = row.marks.length - 1 := by
  aesop

example {n : Nat} (row : CutChain n) : ∀ b ∈ blocksOf row, b.1 < b.2 := by
  rfl

example {n : Nat} (row : CutChain n) : ∀ b ∈ blocksOf row, b.1 < b.2 := by
  decide

example {n : Nat} (row : CutChain n) : ∀ b ∈ blocksOf row, b.1 < b.2 := by
  simp

example {n : Nat} (row : CutChain n) : ∀ b ∈ blocksOf row, b.1 < b.2 := by
  omega

example {n : Nat} (row : CutChain n) : ∀ b ∈ blocksOf row, b.1 < b.2 := by
  grind

example {n : Nat} (row : CutChain n) : ∀ b ∈ blocksOf row, b.1 < b.2 := by
  aesop

example {n : Nat} (row : CutChain n) : ∀ b ∈ blocksOf row, b.2 ≤ n := by
  rfl

example {n : Nat} (row : CutChain n) : ∀ b ∈ blocksOf row, b.2 ≤ n := by
  decide

example {n : Nat} (row : CutChain n) : ∀ b ∈ blocksOf row, b.2 ≤ n := by
  simp

example {n : Nat} (row : CutChain n) : ∀ b ∈ blocksOf row, b.2 ≤ n := by
  omega

example {n : Nat} (row : CutChain n) : ∀ b ∈ blocksOf row, b.2 ≤ n := by
  grind

example {n : Nat} (row : CutChain n) : ∀ b ∈ blocksOf row, b.2 ≤ n := by
  aesop

example {n : Nat} (row : CutChain n) :
    (blocksOf row).Pairwise (fun a b => a.2 ≤ b.1) := by
  rfl

example {n : Nat} (row : CutChain n) :
    (blocksOf row).Pairwise (fun a b => a.2 ≤ b.1) := by
  decide

example {n : Nat} (row : CutChain n) :
    (blocksOf row).Pairwise (fun a b => a.2 ≤ b.1) := by
  simp

example {n : Nat} (row : CutChain n) :
    (blocksOf row).Pairwise (fun a b => a.2 ≤ b.1) := by
  omega

example {n : Nat} (row : CutChain n) :
    (blocksOf row).Pairwise (fun a b => a.2 ≤ b.1) := by
  grind

example {n : Nat} (row : CutChain n) :
    (blocksOf row).Pairwise (fun a b => a.2 ≤ b.1) := by
  aesop

example {n : Nat} (row : CutChain n) : (blocksOf row).length ≤ n := by
  rfl

example {n : Nat} (row : CutChain n) : (blocksOf row).length ≤ n := by
  decide

example {n : Nat} (row : CutChain n) : (blocksOf row).length ≤ n := by
  simp

example {n : Nat} (row : CutChain n) : (blocksOf row).length ≤ n := by
  omega

example {n : Nat} (row : CutChain n) : (blocksOf row).length ≤ n := by
  grind

example {n : Nat} (row : CutChain n) : (blocksOf row).length ≤ n := by
  aesop

example {n : Nat} (row : CutChain n) (i : Nat) {k k' : Nat}
    {b b' : Nat × Nat} (hk : (blocksOf row)[k]? = some b) (hk' : (blocksOf row)[k']? = some b')
    (hb : b.1 ≤ i ∧ i < b.2) (hb' : b'.1 ≤ i ∧ i < b'.2) : k = k' := by
  rfl

example {n : Nat} (row : CutChain n) (i : Nat) {k k' : Nat}
    {b b' : Nat × Nat} (hk : (blocksOf row)[k]? = some b) (hk' : (blocksOf row)[k']? = some b')
    (hb : b.1 ≤ i ∧ i < b.2) (hb' : b'.1 ≤ i ∧ i < b'.2) : k = k' := by
  decide

example {n : Nat} (row : CutChain n) (i : Nat) {k k' : Nat}
    {b b' : Nat × Nat} (hk : (blocksOf row)[k]? = some b) (hk' : (blocksOf row)[k']? = some b')
    (hb : b.1 ≤ i ∧ i < b.2) (hb' : b'.1 ≤ i ∧ i < b'.2) : k = k' := by
  simp

example {n : Nat} (row : CutChain n) (i : Nat) {k k' : Nat}
    {b b' : Nat × Nat} (hk : (blocksOf row)[k]? = some b) (hk' : (blocksOf row)[k']? = some b')
    (hb : b.1 ≤ i ∧ i < b.2) (hb' : b'.1 ≤ i ∧ i < b'.2) : k = k' := by
  omega

example {n : Nat} (row : CutChain n) (i : Nat) {k k' : Nat}
    {b b' : Nat × Nat} (hk : (blocksOf row)[k]? = some b) (hk' : (blocksOf row)[k']? = some b')
    (hb : b.1 ≤ i ∧ i < b.2) (hb' : b'.1 ≤ i ∧ i < b'.2) : k = k' := by
  grind

example {n : Nat} (row : CutChain n) (i : Nat) {k k' : Nat}
    {b b' : Nat × Nat} (hk : (blocksOf row)[k]? = some b) (hk' : (blocksOf row)[k']? = some b')
    (hb : b.1 ≤ i ∧ i < b.2) (hb' : b'.1 ≤ i ∧ i < b'.2) : k = k' := by
  aesop

example {n : Nat} (row : CutChain n) (i : Nat) :
    (∃ b ∈ blocksOf row, b.1 ≤ i ∧ i < b.2) ↔
      (∃ lo ∈ row.marks.head?, lo ≤ i) ∧ (∃ hi ∈ row.marks.getLast?, i < hi) := by
  rfl

example {n : Nat} (row : CutChain n) (i : Nat) :
    (∃ b ∈ blocksOf row, b.1 ≤ i ∧ i < b.2) ↔
      (∃ lo ∈ row.marks.head?, lo ≤ i) ∧ (∃ hi ∈ row.marks.getLast?, i < hi) := by
  decide

example {n : Nat} (row : CutChain n) (i : Nat) :
    (∃ b ∈ blocksOf row, b.1 ≤ i ∧ i < b.2) ↔
      (∃ lo ∈ row.marks.head?, lo ≤ i) ∧ (∃ hi ∈ row.marks.getLast?, i < hi) := by
  simp

example {n : Nat} (row : CutChain n) (i : Nat) :
    (∃ b ∈ blocksOf row, b.1 ≤ i ∧ i < b.2) ↔
      (∃ lo ∈ row.marks.head?, lo ≤ i) ∧ (∃ hi ∈ row.marks.getLast?, i < hi) := by
  omega

example {n : Nat} (row : CutChain n) (i : Nat) :
    (∃ b ∈ blocksOf row, b.1 ≤ i ∧ i < b.2) ↔
      (∃ lo ∈ row.marks.head?, lo ≤ i) ∧ (∃ hi ∈ row.marks.getLast?, i < hi) := by
  grind

example {n : Nat} (row : CutChain n) (i : Nat) :
    (∃ b ∈ blocksOf row, b.1 ≤ i ∧ i < b.2) ↔
      (∃ lo ∈ row.marks.head?, lo ≤ i) ∧ (∃ hi ∈ row.marks.getLast?, i < hi) := by
  aesop

example {n : Nat} (cuts : NestedCuts n) {r s : Nat} {lower upper : CutChain n}
    (hrs : r ≤ s) (hr : cuts.rows[r]? = some lower) (hs : cuts.rows[s]? = some upper) :
    ∀ j ∈ upper.marks, j ∈ lower.marks := by
  rfl

example {n : Nat} (cuts : NestedCuts n) {r s : Nat} {lower upper : CutChain n}
    (hrs : r ≤ s) (hr : cuts.rows[r]? = some lower) (hs : cuts.rows[s]? = some upper) :
    ∀ j ∈ upper.marks, j ∈ lower.marks := by
  decide

example {n : Nat} (cuts : NestedCuts n) {r s : Nat} {lower upper : CutChain n}
    (hrs : r ≤ s) (hr : cuts.rows[r]? = some lower) (hs : cuts.rows[s]? = some upper) :
    ∀ j ∈ upper.marks, j ∈ lower.marks := by
  simp

example {n : Nat} (cuts : NestedCuts n) {r s : Nat} {lower upper : CutChain n}
    (hrs : r ≤ s) (hr : cuts.rows[r]? = some lower) (hs : cuts.rows[s]? = some upper) :
    ∀ j ∈ upper.marks, j ∈ lower.marks := by
  omega

example {n : Nat} (cuts : NestedCuts n) {r s : Nat} {lower upper : CutChain n}
    (hrs : r ≤ s) (hr : cuts.rows[r]? = some lower) (hs : cuts.rows[s]? = some upper) :
    ∀ j ∈ upper.marks, j ∈ lower.marks := by
  grind

example {n : Nat} (cuts : NestedCuts n) {r s : Nat} {lower upper : CutChain n}
    (hrs : r ≤ s) (hr : cuts.rows[r]? = some lower) (hs : cuts.rows[s]? = some upper) :
    ∀ j ∈ upper.marks, j ∈ lower.marks := by
  aesop

example {n : Nat} (cuts : NestedCuts n) : Laminar (allBlocks cuts) := by
  rfl

example {n : Nat} (cuts : NestedCuts n) : Laminar (allBlocks cuts) := by
  decide

example {n : Nat} (cuts : NestedCuts n) : Laminar (allBlocks cuts) := by
  simp

example {n : Nat} (cuts : NestedCuts n) : Laminar (allBlocks cuts) := by
  omega

example {n : Nat} (cuts : NestedCuts n) : Laminar (allBlocks cuts) := by
  grind

example {n : Nat} (cuts : NestedCuts n) : Laminar (allBlocks cuts) := by
  aesop

example {n : Nat} (cuts : NestedCuts n) {r s : Nat}
    {lower upper : CutChain n} (hrs : r ≤ s) (hr : cuts.rows[r]? = some lower)
    (hs : cuts.rows[s]? = some upper) :
    ∀ c ∈ blocksOf lower, ∀ b ∈ blocksOf upper,
      c.2 ≤ b.1 ∨ b.2 ≤ c.1 ∨ (b.1 ≤ c.1 ∧ c.2 ≤ b.2) := by
  rfl

example {n : Nat} (cuts : NestedCuts n) {r s : Nat}
    {lower upper : CutChain n} (hrs : r ≤ s) (hr : cuts.rows[r]? = some lower)
    (hs : cuts.rows[s]? = some upper) :
    ∀ c ∈ blocksOf lower, ∀ b ∈ blocksOf upper,
      c.2 ≤ b.1 ∨ b.2 ≤ c.1 ∨ (b.1 ≤ c.1 ∧ c.2 ≤ b.2) := by
  decide

example {n : Nat} (cuts : NestedCuts n) {r s : Nat}
    {lower upper : CutChain n} (hrs : r ≤ s) (hr : cuts.rows[r]? = some lower)
    (hs : cuts.rows[s]? = some upper) :
    ∀ c ∈ blocksOf lower, ∀ b ∈ blocksOf upper,
      c.2 ≤ b.1 ∨ b.2 ≤ c.1 ∨ (b.1 ≤ c.1 ∧ c.2 ≤ b.2) := by
  simp

example {n : Nat} (cuts : NestedCuts n) {r s : Nat}
    {lower upper : CutChain n} (hrs : r ≤ s) (hr : cuts.rows[r]? = some lower)
    (hs : cuts.rows[s]? = some upper) :
    ∀ c ∈ blocksOf lower, ∀ b ∈ blocksOf upper,
      c.2 ≤ b.1 ∨ b.2 ≤ c.1 ∨ (b.1 ≤ c.1 ∧ c.2 ≤ b.2) := by
  omega

example {n : Nat} (cuts : NestedCuts n) {r s : Nat}
    {lower upper : CutChain n} (hrs : r ≤ s) (hr : cuts.rows[r]? = some lower)
    (hs : cuts.rows[s]? = some upper) :
    ∀ c ∈ blocksOf lower, ∀ b ∈ blocksOf upper,
      c.2 ≤ b.1 ∨ b.2 ≤ c.1 ∨ (b.1 ≤ c.1 ∧ c.2 ≤ b.2) := by
  grind

example {n : Nat} (cuts : NestedCuts n) {r s : Nat}
    {lower upper : CutChain n} (hrs : r ≤ s) (hr : cuts.rows[r]? = some lower)
    (hs : cuts.rows[s]? = some upper) :
    ∀ c ∈ blocksOf lower, ∀ b ∈ blocksOf upper,
      c.2 ≤ b.1 ∨ b.2 ≤ c.1 ∨ (b.1 ≤ c.1 ∧ c.2 ≤ b.2) := by
  aesop

example {n : Nat} (cuts : NestedCuts n) (i : Fin n) :
    (MultiAddress cuts i).length = cuts.rows.length := by
  rfl

example {n : Nat} (cuts : NestedCuts n) (i : Fin n) :
    (MultiAddress cuts i).length = cuts.rows.length := by
  decide

example {n : Nat} (cuts : NestedCuts n) (i : Fin n) :
    (MultiAddress cuts i).length = cuts.rows.length := by
  simp

example {n : Nat} (cuts : NestedCuts n) (i : Fin n) :
    (MultiAddress cuts i).length = cuts.rows.length := by
  omega

example {n : Nat} (cuts : NestedCuts n) (i : Fin n) :
    (MultiAddress cuts i).length = cuts.rows.length := by
  grind

example {n : Nat} (cuts : NestedCuts n) (i : Fin n) :
    (MultiAddress cuts i).length = cuts.rows.length := by
  aesop

example {n : Nat} (cuts : NestedCuts n) (i : Fin n) (r k : Nat) :
    (MultiAddress cuts i)[r]? = some (some k) ↔
      ∃ row b, cuts.rows[r]? = some row ∧ (blocksOf row)[k]? = some b ∧
        b.1 ≤ i.val ∧ i.val < b.2 := by
  rfl

example {n : Nat} (cuts : NestedCuts n) (i : Fin n) (r k : Nat) :
    (MultiAddress cuts i)[r]? = some (some k) ↔
      ∃ row b, cuts.rows[r]? = some row ∧ (blocksOf row)[k]? = some b ∧
        b.1 ≤ i.val ∧ i.val < b.2 := by
  decide

example {n : Nat} (cuts : NestedCuts n) (i : Fin n) (r k : Nat) :
    (MultiAddress cuts i)[r]? = some (some k) ↔
      ∃ row b, cuts.rows[r]? = some row ∧ (blocksOf row)[k]? = some b ∧
        b.1 ≤ i.val ∧ i.val < b.2 := by
  simp

example {n : Nat} (cuts : NestedCuts n) (i : Fin n) (r k : Nat) :
    (MultiAddress cuts i)[r]? = some (some k) ↔
      ∃ row b, cuts.rows[r]? = some row ∧ (blocksOf row)[k]? = some b ∧
        b.1 ≤ i.val ∧ i.val < b.2 := by
  omega

example {n : Nat} (cuts : NestedCuts n) (i : Fin n) (r k : Nat) :
    (MultiAddress cuts i)[r]? = some (some k) ↔
      ∃ row b, cuts.rows[r]? = some row ∧ (blocksOf row)[k]? = some b ∧
        b.1 ≤ i.val ∧ i.val < b.2 := by
  grind

example {n : Nat} (cuts : NestedCuts n) (i : Fin n) (r k : Nat) :
    (MultiAddress cuts i)[r]? = some (some k) ↔
      ∃ row b, cuts.rows[r]? = some row ∧ (blocksOf row)[k]? = some b ∧
        b.1 ≤ i.val ∧ i.val < b.2 := by
  aesop

example {n : Nat} (cuts : NestedCuts n) (i : Fin n) (r : Nat) :
    (MultiAddress cuts i)[r]? = some none ↔
      ∃ row, cuts.rows[r]? = some row ∧ ∀ b ∈ blocksOf row, ¬ (b.1 ≤ i.val ∧ i.val < b.2) := by
  rfl

example {n : Nat} (cuts : NestedCuts n) (i : Fin n) (r : Nat) :
    (MultiAddress cuts i)[r]? = some none ↔
      ∃ row, cuts.rows[r]? = some row ∧ ∀ b ∈ blocksOf row, ¬ (b.1 ≤ i.val ∧ i.val < b.2) := by
  decide

example {n : Nat} (cuts : NestedCuts n) (i : Fin n) (r : Nat) :
    (MultiAddress cuts i)[r]? = some none ↔
      ∃ row, cuts.rows[r]? = some row ∧ ∀ b ∈ blocksOf row, ¬ (b.1 ≤ i.val ∧ i.val < b.2) := by
  simp

example {n : Nat} (cuts : NestedCuts n) (i : Fin n) (r : Nat) :
    (MultiAddress cuts i)[r]? = some none ↔
      ∃ row, cuts.rows[r]? = some row ∧ ∀ b ∈ blocksOf row, ¬ (b.1 ≤ i.val ∧ i.val < b.2) := by
  omega

example {n : Nat} (cuts : NestedCuts n) (i : Fin n) (r : Nat) :
    (MultiAddress cuts i)[r]? = some none ↔
      ∃ row, cuts.rows[r]? = some row ∧ ∀ b ∈ blocksOf row, ¬ (b.1 ≤ i.val ∧ i.val < b.2) := by
  grind

example {n : Nat} (cuts : NestedCuts n) (i : Fin n) (r : Nat) :
    (MultiAddress cuts i)[r]? = some none ↔
      ∃ row, cuts.rows[r]? = some row ∧ ∀ b ∈ blocksOf row, ¬ (b.1 ≤ i.val ∧ i.val < b.2) := by
  aesop

example {n : Nat} (cuts : NestedCuts n) {i j : Fin n} (hij : i ≤ j)
    {r k k' : Nat} (hi : (MultiAddress cuts i)[r]? = some (some k))
    (hj : (MultiAddress cuts j)[r]? = some (some k')) : k ≤ k' := by
  rfl

example {n : Nat} (cuts : NestedCuts n) {i j : Fin n} (hij : i ≤ j)
    {r k k' : Nat} (hi : (MultiAddress cuts i)[r]? = some (some k))
    (hj : (MultiAddress cuts j)[r]? = some (some k')) : k ≤ k' := by
  decide

example {n : Nat} (cuts : NestedCuts n) {i j : Fin n} (hij : i ≤ j)
    {r k k' : Nat} (hi : (MultiAddress cuts i)[r]? = some (some k))
    (hj : (MultiAddress cuts j)[r]? = some (some k')) : k ≤ k' := by
  simp

example {n : Nat} (cuts : NestedCuts n) {i j : Fin n} (hij : i ≤ j)
    {r k k' : Nat} (hi : (MultiAddress cuts i)[r]? = some (some k))
    (hj : (MultiAddress cuts j)[r]? = some (some k')) : k ≤ k' := by
  omega

example {n : Nat} (cuts : NestedCuts n) {i j : Fin n} (hij : i ≤ j)
    {r k k' : Nat} (hi : (MultiAddress cuts i)[r]? = some (some k))
    (hj : (MultiAddress cuts j)[r]? = some (some k')) : k ≤ k' := by
  grind

example {n : Nat} (cuts : NestedCuts n) {i j : Fin n} (hij : i ≤ j)
    {r k k' : Nat} (hi : (MultiAddress cuts i)[r]? = some (some k))
    (hj : (MultiAddress cuts j)[r]? = some (some k')) : k ≤ k' := by
  aesop

example {n : Nat} (cuts : NestedCuts n) (i : Fin n)
    {r s k : Nat} (hrs : r ≤ s) (hs : (MultiAddress cuts i)[s]? = some (some k)) :
    ∃ k', (MultiAddress cuts i)[r]? = some (some k') := by
  rfl

example {n : Nat} (cuts : NestedCuts n) (i : Fin n)
    {r s k : Nat} (hrs : r ≤ s) (hs : (MultiAddress cuts i)[s]? = some (some k)) :
    ∃ k', (MultiAddress cuts i)[r]? = some (some k') := by
  decide

example {n : Nat} (cuts : NestedCuts n) (i : Fin n)
    {r s k : Nat} (hrs : r ≤ s) (hs : (MultiAddress cuts i)[s]? = some (some k)) :
    ∃ k', (MultiAddress cuts i)[r]? = some (some k') := by
  simp

example {n : Nat} (cuts : NestedCuts n) (i : Fin n)
    {r s k : Nat} (hrs : r ≤ s) (hs : (MultiAddress cuts i)[s]? = some (some k)) :
    ∃ k', (MultiAddress cuts i)[r]? = some (some k') := by
  omega

example {n : Nat} (cuts : NestedCuts n) (i : Fin n)
    {r s k : Nat} (hrs : r ≤ s) (hs : (MultiAddress cuts i)[s]? = some (some k)) :
    ∃ k', (MultiAddress cuts i)[r]? = some (some k') := by
  grind

example {n : Nat} (cuts : NestedCuts n) (i : Fin n)
    {r s k : Nat} (hrs : r ≤ s) (hs : (MultiAddress cuts i)[s]? = some (some k)) :
    ∃ k', (MultiAddress cuts i)[r]? = some (some k') := by
  aesop

example {n : Nat} (cuts : NestedCuts n) (h3 : ThreeFold cuts)
    {r : Nat} {lower upper : CutChain n} (hr : cuts.rows[r]? = some lower)
    (hs : cuts.rows[r + 1]? = some upper) :
    3 * (blocksOf upper).length ≤ (blocksOf lower).length := by
  rfl

example {n : Nat} (cuts : NestedCuts n) (h3 : ThreeFold cuts)
    {r : Nat} {lower upper : CutChain n} (hr : cuts.rows[r]? = some lower)
    (hs : cuts.rows[r + 1]? = some upper) :
    3 * (blocksOf upper).length ≤ (blocksOf lower).length := by
  decide

example {n : Nat} (cuts : NestedCuts n) (h3 : ThreeFold cuts)
    {r : Nat} {lower upper : CutChain n} (hr : cuts.rows[r]? = some lower)
    (hs : cuts.rows[r + 1]? = some upper) :
    3 * (blocksOf upper).length ≤ (blocksOf lower).length := by
  simp

example {n : Nat} (cuts : NestedCuts n) (h3 : ThreeFold cuts)
    {r : Nat} {lower upper : CutChain n} (hr : cuts.rows[r]? = some lower)
    (hs : cuts.rows[r + 1]? = some upper) :
    3 * (blocksOf upper).length ≤ (blocksOf lower).length := by
  omega

example {n : Nat} (cuts : NestedCuts n) (h3 : ThreeFold cuts)
    {r : Nat} {lower upper : CutChain n} (hr : cuts.rows[r]? = some lower)
    (hs : cuts.rows[r + 1]? = some upper) :
    3 * (blocksOf upper).length ≤ (blocksOf lower).length := by
  grind

example {n : Nat} (cuts : NestedCuts n) (h3 : ThreeFold cuts)
    {r : Nat} {lower upper : CutChain n} (hr : cuts.rows[r]? = some lower)
    (hs : cuts.rows[r + 1]? = some upper) :
    3 * (blocksOf upper).length ≤ (blocksOf lower).length := by
  aesop

example {n : Nat} (cuts : NestedCuts n) (h3 : ThreeFold cuts)
    {r : Nat} {row : CutChain n} (hr : cuts.rows[r]? = some row) :
    (blocksOf row).length * 3 ^ r ≤ n := by
  rfl

example {n : Nat} (cuts : NestedCuts n) (h3 : ThreeFold cuts)
    {r : Nat} {row : CutChain n} (hr : cuts.rows[r]? = some row) :
    (blocksOf row).length * 3 ^ r ≤ n := by
  decide

example {n : Nat} (cuts : NestedCuts n) (h3 : ThreeFold cuts)
    {r : Nat} {row : CutChain n} (hr : cuts.rows[r]? = some row) :
    (blocksOf row).length * 3 ^ r ≤ n := by
  simp

example {n : Nat} (cuts : NestedCuts n) (h3 : ThreeFold cuts)
    {r : Nat} {row : CutChain n} (hr : cuts.rows[r]? = some row) :
    (blocksOf row).length * 3 ^ r ≤ n := by
  omega

example {n : Nat} (cuts : NestedCuts n) (h3 : ThreeFold cuts)
    {r : Nat} {row : CutChain n} (hr : cuts.rows[r]? = some row) :
    (blocksOf row).length * 3 ^ r ≤ n := by
  grind

example {n : Nat} (cuts : NestedCuts n) (h3 : ThreeFold cuts)
    {r : Nat} {row : CutChain n} (hr : cuts.rows[r]? = some row) :
    (blocksOf row).length * 3 ^ r ≤ n := by
  aesop

example {n : Nat} (cuts : NestedCuts n) (h3 : ThreeFold cuts)
    {r : Nat} {row : CutChain n} (hr : cuts.rows[r]? = some row)
    (hne : blocksOf row ≠ []) : 3 ^ r ≤ n := by
  rfl

example {n : Nat} (cuts : NestedCuts n) (h3 : ThreeFold cuts)
    {r : Nat} {row : CutChain n} (hr : cuts.rows[r]? = some row)
    (hne : blocksOf row ≠ []) : 3 ^ r ≤ n := by
  decide

example {n : Nat} (cuts : NestedCuts n) (h3 : ThreeFold cuts)
    {r : Nat} {row : CutChain n} (hr : cuts.rows[r]? = some row)
    (hne : blocksOf row ≠ []) : 3 ^ r ≤ n := by
  simp

example {n : Nat} (cuts : NestedCuts n) (h3 : ThreeFold cuts)
    {r : Nat} {row : CutChain n} (hr : cuts.rows[r]? = some row)
    (hne : blocksOf row ≠ []) : 3 ^ r ≤ n := by
  omega

example {n : Nat} (cuts : NestedCuts n) (h3 : ThreeFold cuts)
    {r : Nat} {row : CutChain n} (hr : cuts.rows[r]? = some row)
    (hne : blocksOf row ≠ []) : 3 ^ r ≤ n := by
  grind

example {n : Nat} (cuts : NestedCuts n) (h3 : ThreeFold cuts)
    {r : Nat} {row : CutChain n} (hr : cuts.rows[r]? = some row)
    (hne : blocksOf row ≠ []) : 3 ^ r ≤ n := by
  aesop

end Chan.Proofs.CutChainBasics
