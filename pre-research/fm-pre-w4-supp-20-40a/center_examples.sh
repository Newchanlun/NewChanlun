#!/usr/bin/env bash
set -euo pipefail
d=/var/tmp/fm-pre-w4-supp-20-40a
src="$d/CenterExamples.lean"
trap 'rm -f "$src"' EXIT
cat > "$src" <<'LEAN'
import Chan.Proofs.CenterBasics
import Chan.Proofs.SymmetryBasics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Path
open Chan.Proofs.InterfaceLaws (centerMapEmb)
open Chan.Proofs.SymmetryBasics (embDual embUndual)

def mkSeg (d : Dir) (lo hi : ℚ) (h : lo ≤ hi) (i : Nat) : Seg ℚ :=
  match d with
  | .up => ⟨.up, ⟨lo, hi, h⟩, ⟨i, i+1, Nat.le_succ i⟩, lo, hi, ⟨le_rfl, h⟩, ⟨h, le_rfl⟩⟩
  | .down => ⟨.down, ⟨lo, hi, h⟩, ⟨i, i+1, Nat.le_succ i⟩, hi, lo, ⟨h, le_rfl⟩, ⟨le_rfl, h⟩⟩

def z : Option (Center ℚ) :=
  let a := mkSeg .up (1/3) (5/2) (by decide +kernel) 8
  let b := mkSeg .down (1/2) 2 (by decide +kernel) 10
  let c := mkSeg .up (-1) (3/2) (by decide +kernel) 12
  let d := mkSeg .down 1 3 (by decide +kernel) 14
  window? (List.replicate 4 a ++ [a,b,c,d]) 4 8

def aff : OrderEmb ℚ ℚ :=
  ⟨fun x => 2*x+1/3, fun x y => ⟨by intro h; linarith, by intro h; linarith⟩⟩

example : z.map (fun x => (x.start, x.stop, x.core.lo, x.core.hi)) =
    some (4, 8, 1/2, 3/2) := by decide +kernel

example : z.map (fun x =>
    decide ((centerMapEmb aff x).dual = centerMapEmb (embDual aff) x.dual)) =
    some true := by decide +kernel

example : z.map (fun x => decide (centerMapEmb embUndual x.dual.dual = x)) =
    some true := by decide +kernel
LEAN
bash "$(dirname "$0")/check.sh" "$src"
