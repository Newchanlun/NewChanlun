import Predicates

open FM15Review Chan.Defs.Alt Chan.Proofs.CutChainBasics

namespace Enum15

def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => let tail := subsets xs; tail ++ tail.map (x :: ·)

def nonemptySubs (xs : List Nat) := (subsets xs).filter (!·.isEmpty)

def row! (n : Nat) (xs : List Nat) : IO (CutChain n) := do
  if h : xs ≠ [] ∧ xs.IsChain (· < ·) ∧ ∀ i ∈ xs, i ≤ n then
    return ⟨xs, h.1, h.2.1, h.2.2⟩
  throw (IO.userError s!"切点链非法：{n} {xs}")

def tower! {n} (rows : List (CutChain n)) : IO (NestedCuts n) := do
  if h : ∀ p ∈ rows.zip rows.tail, ∀ j ∈ p.2.marks, j ∈ p.1.marks then return ⟨rows, h⟩
  throw (IO.userError s!"嵌套非法：{rows.map CutChain.marks}")

structure Counts where
  scan : Nat := 0
  guard : Nat := 0
  live : Nat := 0
  two : Nat := 0
  three : Nat := 0
deriving Inhabited

def three? {n} (c : NestedCuts n) : Bool :=
  letI : Decidable (ThreeFold c) := by unfold ThreeFold; infer_instance
  decide (ThreeFold c)

def sample (tag n : Nat) (rows : List (CutChain n)) (z : Counts) : IO Counts := do
  let c ← tower! rows
  let z : Counts := {z with scan := z.scan + 1}
  if tag ≥ 16 && !three? c then return z
  unless checkTower tag n c do
    throw (IO.userError s!"反例：编号 {tag}，n={n}，切点 {rows.map CutChain.marks}")
  if tag ≥ 17 && (rows.take 1).all (fun first =>
      (blocksOf first).all (fun b => decide (b.1 + 3 ≤ b.2))) then
    for (row, r) in rows.zipIdx do
      if tag == 17 then
        unless (blocksOf row).length ≤ n / 3^(r+1) do
          throw (IO.userError s!"替换计数界反例：{n} {rows.map CutChain.marks} {r}")
      else if !(blocksOf row).isEmpty then
        unless 3^(r+1) ≤ n do
          throw (IO.userError s!"替换深度界反例：{n} {rows.map CutChain.marks} {r}")
  let live := match tag with
    | 16 => decide (2 ≤ rows.length)
    | 17 => !rows.isEmpty
    | 18 => rows.any (fun row => !(blocksOf row).isEmpty)
    | _ => true
  let full := rows.all (fun row => !(blocksOf row).isEmpty)
  return {scan := z.scan, guard := z.guard+1, live := z.live + live.toNat,
          two := z.two + (full && rows.length == 2).toNat,
          three := z.three + (full && rows.length == 3).toNat}

def byN (tag n : Nat) : IO Counts := do
  let mut z : Counts := {}
  if tag > 7 then z ← sample tag n [] z
  for xs in nonemptySubs (List.range (n+1)) do
    let a ← row! n xs
    if tag ≤ 7 then
      unless checkRow tag n a do throw (IO.userError s!"单行反例：{tag} {n} {xs}")
      z := {z with scan := z.scan+1, guard := z.guard+1, live := z.live+1}
    else
      z ← sample tag n [a] z
      for ys in nonemptySubs xs do
        let b ← row! n ys
        z ← sample tag n [a,b] z
        for ts in nonemptySubs ys do
          let d ← row! n ts
          z ← sample tag n [a,b,d] z
  return z

def run (tag : Nat) : IO Unit := do
  for n in List.range (if tag ≥ 16 then 10 else 7) do
    let z ← byN tag n
    let expected := if tag ≤ 7 then 2^(n+1)-1 else 4^(n+1)
    unless z.scan == expected do throw (IO.userError s!"独立计数不符：{tag} {n} {z.scan} {expected}")
    IO.println s!"{tag} {n} {z.scan} {z.guard} {z.live} {z.two} {z.three}"

end Enum15

def main (args : List String) : IO Unit := do
  let some tag := args.head?.bind String.toNat? | throw (IO.userError "需给编号")
  Enum15.run tag
