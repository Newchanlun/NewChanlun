import Fm15AStmts

open Chan.Defs.Alt Chan.Proofs.CutChainBasics

namespace FM15Review

abbrev Block := Nat × Nat

def contains (b : Block) (i : Nat) : Bool := decide (b.1 ≤ i ∧ i < b.2)

def AtBlock {n} (row : CutChain n) (i k : Nat) : Bool :=
  ((blocksOf row)[k]?).any (contains · i)

def checkRow (tag n : Nat) (row : CutChain n) : Bool := Id.run do
  let bs := blocksOf row
  match tag with
  | 1 => return decide (bs.length = row.marks.length - 1)
  | 2 => return decide (∀ b ∈ bs, b.1 < b.2)
  | 3 => return decide (∀ b ∈ bs, b.2 ≤ n)
  | 4 => return decide (bs.Pairwise (fun a b => a.2 ≤ b.1))
  | 5 => return decide (bs.length ≤ n)
  | 6 =>
    for i in List.range (n+2) do
      let ks := (List.range bs.length).filter (AtBlock row i)
      unless ks.all (fun k => ks.all (fun k' => k == k')) do return false
    return true
  | 7 =>
    for i in List.range (n+2) do
      let rhs := row.marks.head?.any (· ≤ i) && row.marks.getLast?.any (i < ·)
      unless bs.any (contains · i) == rhs do return false
    return true
  | _ => return false

def checkTower (tag n : Nat) (cuts : NestedCuts n) : Bool := Id.run do
  let rows := cuts.rows
  let rs := List.range rows.length
  match tag with
  | 8 | 10 =>
    for (lower, r) in rows.zipIdx do
      for (upper, s) in rows.zipIdx do
        if r ≤ s then
          if tag == 8 then
            unless upper.marks.all (fun j => lower.marks.contains j) do return false
          else
            for c in blocksOf lower do
              for b in blocksOf upper do
                unless decide (c.2 ≤ b.1 ∨ b.2 ≤ c.1 ∨ (b.1 ≤ c.1 ∧ c.2 ≤ b.2)) do return false
    return true
  | 9 => return (by exact decide (Laminar (allBlocks cuts)))
  | 11 | 12 | 13 | 14 | 15 =>
    for i in List.finRange n do
      let addr := MultiAddress cuts i
      match tag with
      | 11 =>
        unless addr.length == rows.length do return false
      | 12 =>
        for r in List.range (max addr.length rows.length + 1) do
          let entry := addr[r]?
          -- 正常块号加首个越界值，并含返回值自身，防止漏掉过大的错误地址。
          let extra := entry.join.toList
          for k in (List.range (n+1)) ++ extra do
            let rhs := rows[r]?.any (fun row => AtBlock row i.val k)
            unless (entry == some (some k)) == rhs do return false
      | 13 =>
        for r in List.range (max addr.length rows.length + 1) do
          let rhs := rows[r]?.any (fun row => !(blocksOf row).any (contains · i.val))
          unless (addr[r]? == some none) == rhs do return false
      | 14 =>
        for j in List.finRange n do
          if i ≤ j then
            let addr' := MultiAddress cuts j
            for r in List.range (min addr.length addr'.length) do
              if let some k := addr[r]?.join then
                if let some k' := addr'[r]?.join then
                  unless k ≤ k' do return false
      | _ =>
        for (op, s) in addr.zipIdx do
          if op.isSome then
            for r in List.range (s+1) do
              unless addr[r]?.join.isSome do return false
    return true
  | 16 =>
    for p in rows.zip rows.tail do
      unless 3 * (blocksOf p.2).length ≤ (blocksOf p.1).length do return false
    return true
  | 17 | 18 =>
    for (row, r) in rows.zipIdx do
      let bs := blocksOf row
      if tag == 17 then
        unless bs.length * 3 ^ r ≤ n do return false
      else if !bs.isEmpty then
        unless 3 ^ r ≤ n do return false
    return true
  | _ => return false

end FM15Review
