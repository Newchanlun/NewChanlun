#!/usr/bin/env bash
set -euo pipefail
root=/var/tmp/fm-pre-w4-draft-fm30-delay
cd "$root/repo/formal_math"
export FM_TMPDIR="$root/tmp"
source ../scripts/fm_env.sh
cat > "$root/Enumerate.lean" <<'LEAN'
import Chan.Defs.Base.Kline
import Chan.Defs.Path.History

open Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path

abbrev Price := Fin 4

def bars : List (Bar Price) :=
  (List.finRange 4).flatMap fun lo =>
    (List.finRange 4).filterMap fun hi =>
      if ok : lo ≤ hi then some ⟨lo, hi, ok⟩ else none

def histories : Nat → List (History (Bar Price))
  | 0 => [[]]
  | n + 1 => bars.flatMap fun b => (histories n).map (b :: ·)

def ranges (out : List (MergedBar Price)) (i : Nat) : Option (Price × Price) :=
  out[i]?.map fun a => (a.range.lo, a.range.hi)

def spans (out : List (MergedBar Price)) (i : Nat) : Option (Nat × Nat) :=
  out[i]?.map fun a => (a.source.first, a.source.last)

def owner (out : List (MergedBar Price)) (i : Nat) : Option Nat :=
  out.findIdx? fun a => decide (a.source.first ≤ i ∧ i ≤ a.source.last)

structure Totals where
  checks : Nat := 0
  ownerChanges : Nat := 0
  rangeChanges : Nat := 0
  rangeRewrites : Nat := 0
  spanChanges : Nat := 0
  spanRewrites : Nat := 0
  countChanges : Nat := 0
  deriving Repr, Inhabited

def run (dir : Dir) (samples : List (History (Bar Price))) : IO Unit := do
  let mut totals : Array Totals := Array.replicate 5 {}
  for h in samples do
    let out := klineNormalize ⟨dir⟩ h
    let n := h.length
    let prefixes := (List.range n).toArray.map fun j =>
      klineNormalize ⟨dir⟩ (h.take (j+1))
    for k in [:5] do
      let mut t := totals[k]!
      for i in [:n-k] do
        let pre := prefixes[i+k]!
        let rp := ranges pre i
        let rf := ranges out i
        let sp := spans pre i
        let sf := spans out i
        t := {
          checks := t.checks + 1
          ownerChanges := t.ownerChanges + (if owner pre i != owner out i then 1 else 0)
          rangeChanges := t.rangeChanges + (if rp != rf then 1 else 0)
          rangeRewrites := t.rangeRewrites + (if rp.isSome && rf.isSome && rp != rf then 1 else 0)
          spanChanges := t.spanChanges + (if sp != sf then 1 else 0)
          spanRewrites := t.spanRewrites + (if sp.isSome && sf.isSome && sp != sf then 1 else 0)
          countChanges := t.countChanges + (if pre.length != out.length then 1 else 0) }
      totals := totals.set! k t
  for k in [:5] do
    IO.println s!"k={k}: {reprStr totals[k]!}"

#eval do
  let lengths := (List.range 6).map histories
  IO.println s!"合法 K 线数：{bars.length}，各长度历史数：{lengths.map List.length}"
  IO.println "初始向上"
  run .up lengths.flatten
  IO.println "初始向下"
  run .down lengths.flatten
LEAN
lake env lean "$root/Enumerate.lean"
