import Fm14Stmts
import Mathlib.Data.Fintype.Pi
open Chan.Defs.Order Chan.Defs.Path Chan.Proofs.SymmetryBasics
namespace Test
def bars (k : Nat) : List (Bar (Fin k)) := (List.finRange k).flatMap fun a =>
  (List.finRange k).filterMap fun b => if h : a ≤ b then some ⟨a,b,h⟩ else none
def funcs (α : Type) (as : List α) : (k : Nat) → List (Fin k → α)
  | 0 => [Fin.elim0]
  | n+1 => as.flatMap fun a => (funcs α as n).map fun f => Fin.cases a f
def embs (k l : Nat) : List (OrderEmb (Fin k) (Fin l)) :=
  (funcs _ (List.finRange l) k).filterMap fun f =>
    if h : ∀ (i j : Fin k), i < j → f i < f j then some (OrderEmb.strict f (fun {i j} hij => h i j hij)) else none
def words {α : Type} (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => alphabet.flatMap fun a => (words alphabet n).map (a :: ·)
def allLists (k : Nat) := (List.range 4).flatMap (words (bars k))
def coords {k : Nat} (xs : List (Bar (Fin k))) : List Nat := xs.flatMap fun a => [a.lo.val,a.hi.val]
def matrix {k : Nat} (xs : List (Bar (Fin k))) : List Bool :=
  (coords xs).flatMap fun a => (coords xs).map fun b => decide (a ≤ b)
def dom := List.range 5

#eval show IO Unit from do
  let mut total := 0
  let mut bad := 0
  for k in dom do
    for a in bars k do
      for b in bars k do
        total := total + 1
        unless decide (dualBar a = dualBar b → a = b) do bad := bad + 1
  IO.println s!"ROW dualBar_injective {total} {bad}"

#eval show IO Unit from do
  let mut total := 0
  let mut bad := 0
  for k in dom do
    for a in bars k do
      total := total + 1
      unless decide (mapBarEmb embUndual (dualBar (dualBar a)) = a) do bad := bad + 1
  IO.println s!"ROW dualBar_dualBar {total} {bad}"

#eval show IO Unit from do
  let mut total := 0
  let mut bad := 0
  for k in dom do
    for a in bars k do
      for b in bars k do
        total := total + 1
        unless decide ((dualBar a).contains (dualBar b) ↔ a.contains b) do bad := bad + 1
  IO.println s!"ROW dualBar_contains {total} {bad}"

#eval show IO Unit from do
  let mut total := 0
  let mut bad := 0
  for k in dom do
    for a in bars k do
      for b in bars k do
        total := total + 1
        unless decide (gapUp (dualBar a) (dualBar b) ↔ gapDown a b) do bad := bad + 1
  IO.println s!"ROW dualBar_gapUp {total} {bad}"

#eval show IO Unit from do
  let mut total := 0
  let mut bad := 0
  for k in dom do
    for a in bars k do
      for b in bars k do
        total := total + 1
        unless decide (gapDown (dualBar a) (dualBar b) ↔ gapUp a b) do bad := bad + 1
  IO.println s!"ROW dualBar_gapDown {total} {bad}"

#eval show IO Unit from do
  let mut total := 0
  let mut bad := 0
  for k in dom do
    for a in bars k do
      for b in bars k do
        total := total + 1
        unless decide ((dualBar a).strictUp (dualBar b) ↔ a.strictDown b) do bad := bad + 1
  IO.println s!"ROW dualBar_strictUp {total} {bad}"

#eval show IO Unit from do
  let mut total := 0
  let mut bad := 0
  for k in dom do
    for a in bars k do
      for b in bars k do
        total := total + 1
        unless decide ((dualBar a).strictDown (dualBar b) ↔ a.strictUp b) do bad := bad + 1
  IO.println s!"ROW dualBar_strictDown {total} {bad}"

#eval show IO Unit from do
  let mut total := 0
  let mut bad := 0
  for k in dom do
    for l in dom do
      for f in embs k l do
        for i in List.finRange k do
          for j in List.finRange k do
            total := total + 1
            unless decide (f.apply i = f.apply j → i = j) do bad := bad + 1
  IO.println s!"ROW emb_injective {total} {bad}"

#eval show IO Unit from do
  let mut total := 0
  let mut bad := 0
  for k in dom do
    for l in dom do
      for f in embs k l do
        for i in List.finRange k do
          for j in List.finRange k do
            total := total + 1
            unless decide (i < j → f.apply i < f.apply j) do bad := bad + 1
  IO.println s!"ROW emb_strictMono {total} {bad}"

#eval show IO Unit from do
  let mut total := 0
  let mut bad := 0
  for k in dom do
    for l in dom do
      for f in embs k l do
        for a in bars k do
          for b in bars k do
            total := total + 1
            unless decide (mapBarEmb f a = mapBarEmb f b → a = b) do bad := bad + 1
  IO.println s!"ROW mapBarEmb_injective {total} {bad}"

#eval show IO Unit from do
  let mut total := 0
  let mut bad := 0
  for k in dom do
    for a in bars k do
      total := total + 1
      unless decide (mapBarEmb embId a = a) do bad := bad + 1
  IO.println s!"ROW mapBarEmb_id {total} {bad}"

#eval show IO Unit from do
  let mut total := 0
  let mut bad := 0
  for k in dom do
    for l in dom do
      for r in dom do
        for f in embs k l do
          for g in embs l r do
            for a in bars k do
              total := total + 1
              unless decide (mapBarEmb (embComp g f) a = mapBarEmb g (mapBarEmb f a)) do bad := bad + 1
  IO.println s!"ROW mapBarEmb_comp {total} {bad}"

#eval show IO Unit from do
  let mut total := 0
  let mut bad := 0
  for k in dom do
    for l in dom do
      for f in embs k l do
        for a in bars k do
          total := total + 1
          unless decide (dualBar (mapBarEmb f a) = mapBarEmb (embDual f) (dualBar a)) do bad := bad + 1
  IO.println s!"ROW mapBarEmb_dualBar {total} {bad}"

#eval show IO Unit from do
  let mut total := 0
  let mut bad := 0
  for k in dom do
    for l in dom do
      for f in embs k l do
        for a in bars k do
          total := total + 1
          unless decide (mapBarEmb f a = (embQuantizer f).mapBar a) do bad := bad + 1
  IO.println s!"ROW mapBarEmb_eq_mapBar {total} {bad}"

#eval show IO Unit from do
  let mut total := 0
  let mut bad := 0
  for k in dom do
    for l in dom do
      for f in embs k l do
        for a in bars k do
          for b in bars k do
            total := total + 1
            unless decide ((mapBarEmb f a).contains (mapBarEmb f b) ↔ a.contains b) do bad := bad + 1
  IO.println s!"ROW mapBarEmb_contains {total} {bad}"

#eval show IO Unit from do
  let mut total := 0
  let mut bad := 0
  for k in dom do
    for l in dom do
      for f in embs k l do
        for a in bars k do
          for b in bars k do
            total := total + 1
            unless decide (gapUp (mapBarEmb f a) (mapBarEmb f b) ↔ gapUp a b) do bad := bad + 1
  IO.println s!"ROW mapBarEmb_gapUp {total} {bad}"

#eval show IO Unit from do
  let mut total := 0
  let mut bad := 0
  for k in dom do
    for l in dom do
      for f in embs k l do
        for a in bars k do
          for b in bars k do
            total := total + 1
            unless decide (gapDown (mapBarEmb f a) (mapBarEmb f b) ↔ gapDown a b) do bad := bad + 1
  IO.println s!"ROW mapBarEmb_gapDown {total} {bad}"

#eval show IO Unit from do
  let mut total := 0
  let mut bad := 0
  for k in dom do
    for l in dom do
      for f in embs k l do
        for a in bars k do
          for b in bars k do
            total := total + 1
            unless decide ((mapBarEmb f a).strictUp (mapBarEmb f b) ↔ a.strictUp b) do bad := bad + 1
  IO.println s!"ROW mapBarEmb_strictUp {total} {bad}"

#eval show IO Unit from do
  let mut total := 0
  let mut bad := 0
  for k in dom do
    for l in dom do
      for f in embs k l do
        for a in bars k do
          for b in bars k do
            total := total + 1
            unless decide ((mapBarEmb f a).strictDown (mapBarEmb f b) ↔ a.strictDown b) do bad := bad + 1
  IO.println s!"ROW mapBarEmb_strictDown {total} {bad}"

#eval show IO Unit from do
  let mut total := 0
  let mut bad := 0
  for k in dom do
    for l in dom do
      for f in embs k l do
        for a in bars k do
          for i in List.finRange k do
            total := total + 1
            unless decide (strictAbove (mapBarEmb f a) (f.apply i) ↔ strictAbove a i) do bad := bad + 1
  IO.println s!"ROW mapBarEmb_strictAbove {total} {bad}"

#eval show IO Unit from do
  let mut total := 0
  let mut bad := 0
  for k in dom do
    for l in dom do
      for f in embs k l do
        for a in bars k do
          for i in List.finRange k do
            total := total + 1
            unless decide (strictBelow (mapBarEmb f a) (f.apply i) ↔ strictBelow a i) do bad := bad + 1
  IO.println s!"ROW mapBarEmb_strictBelow {total} {bad}"

#eval show IO Unit from do
  let mut total := 0
  let mut bad := 0
  for k in dom do
    for l in dom do
      for f in embs k l do
        for xs in allLists k do
          total := total + 1
          unless decide (matrix xs = matrix (xs.map (mapBarEmb f)) ∧ xs.length = (xs.map (mapBarEmb f)).length) do bad := bad + 1
  IO.println s!"ROW sameOrderType_map_emb {total} {bad}"

#eval show IO Unit from do
  let mut total := 0
  let mut bad := 0
  for k in dom do
    for xs in allLists k do
      total := total + 1
      unless decide (matrix xs = matrix (SmallModel.compress xs).cells ∧ xs.length = (SmallModel.compress xs).cells.length) do bad := bad + 1
  IO.println s!"ROW compress_sameOrderType {total} {bad}"

#eval show IO Unit from do
  for k in dom do
    for xs in allLists k do
      IO.println s!"DATA {k}|{coords xs}|{matrix xs}|{decide (overlapsList? xs)}"
#eval show IO Unit from do
  for n in List.range 4 do
    let k := 2*n+1
    for xs in words (bars k) n do
      IO.println s!"SMALL {n}|{coords xs}"
end Test

