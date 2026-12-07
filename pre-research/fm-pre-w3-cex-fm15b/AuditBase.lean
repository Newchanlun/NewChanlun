import Chan.Defs.Alt.Zigzag
import Chan.Proofs.SymmetryBasics
import Chan.Defs.Center.Center
open Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Proofs.SymmetryBasics
namespace FM
def withSource {P : Type} [LinearOrder P] (s : Seg P) (sp : Span) : Seg P :=
  ⟨s.dir, s.range, sp, s.entry, s.exit, s.entryInside, s.exitInside⟩
def dirs : List Dir := [.up,.down]
def spans : List Span := [⟨0,0,by decide⟩,⟨0,1,by decide⟩,⟨1,1,by decide⟩]
def bars (k : Nat) : List (Bar (Fin k)) := do
  let a ← List.finRange k
  let b ← List.finRange k
  if h : a ≤ b then return ⟨a,b,h⟩ else []
def segs (k : Nat) (d : Dir) (full : Bool) : List (Seg (Fin k)) := do
  let b ← bars k
  if !full then return ⟨d,b,⟨0,0,by decide⟩,b.lo,b.hi,⟨le_rfl,b.ordered⟩,⟨b.ordered,le_rfl⟩⟩
  let p ← List.finRange k
  let q ← List.finRange k
  let sp ← spans
  if h : b.lo ≤ p ∧ p ≤ b.hi then
    if j : b.lo ≤ q ∧ q ≤ b.hi then return ⟨d,b,sp,p,q,h,j⟩ else []
  else []
def seqs {k : Nat} (alphabet : Dir → List (Seg (Fin k))) : Nat → Dir → List (List (Seg (Fin k)))
  | 0, _ => [[]]
  | n+1, d =>
    let tails := seqs alphabet n d.flip
    (alphabet d).flatMap fun a => tails.map (a :: ·)
def alts {k : Nat} (alphabet : Dir → List (Seg (Fin k))) (n : Nat) : List (AltSeq (Fin k)) :=
  ((if n == 0 then [Dir.up] else dirs).flatMap (seqs alphabet n)).filterMap fun xs =>
    if h : xs.IsChain (fun a b => a.dir ≠ b.dir) then some ⟨xs,h⟩ else none
def joined {P : Type} [LinearOrder P] (xs : List (Seg P)) : Bool :=
  (xs.zip xs.tail).all fun p => p.1.zigEnd == p.2.zigStart
structure Count where
  tests : Nat := 0
  active : Nat := 0
  fails : Nat := 0
  deriving Repr, Inhabited
def Count.hit (s : Count) (b : Option Bool) : Count :=
  ⟨s.tests+1, s.active + (if b.isSome then 1 else 0), s.fails + (if b == some false then 1 else 0)⟩
abbrev Counts := Array Count
def put (c : Counts) (id : Nat) (b : Option Bool) : Counts :=
  c.modify id (·.hit b)
def init : Counts := Array.replicate 60 {}
def emit (label : String) (c : Counts) : IO Unit := do
  for i in [:c.size] do
    let t := c[i]!
    if t.tests > 0 then
      IO.println s!"行 {label} {i} {t.tests} {t.active} {t.fails}"
      if t.fails > 0 then throw (IO.userError s!"发现反例 {i}")
end FM

