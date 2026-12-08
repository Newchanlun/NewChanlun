#!/usr/bin/env bash
set -eo pipefail
root=/var/tmp/fm-pre-w4-draft-fm30-settled
cd "$root/repo"
export FM_TMPDIR="$root/tmp"
source scripts/fm_env.sh
set -u
cd formal_math
cat > "$root/EnumerateSettled.lean" <<'LEAN'
import Chan.Proofs.Fm30SettledStmts

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Proofs.KlineBasics

def bars (q : Nat) : List (Bar (Fin q)) :=
  (List.finRange q).flatMap fun lo => (List.finRange q).filterMap fun hi =>
    if h : lo ≤ hi then some ⟨lo, hi, h⟩ else none

def histories {A : Type} (alphabet : List A) : Nat → List (List A)
  | 0 => [[]]
  | n + 1 =>
    let tails := histories alphabet n
    alphabet.flatMap fun b => tails.map (b :: ·)

def scan (q : Nat) (d : Dir) (bound : Nat) : IO Unit := do
  let p : InitIncludePolicy := ⟨d⟩
  let mut hs := 0
  let mut anchors := 0
  let mut zeroDiff := 0
  let mut oneDiff := 0
  let mut dcZero := 0
  let mut dcZeroDiff := 0
  let mut dcOne := 0
  let mut dcOneAbsent := 0
  let mut dcOneDiff := 0
  for n in List.range (bound + 1) do
    for h in histories (bars q) n do
      hs := hs + 1
      let out := (klineNormalize p h).dropLast
      for (a, j) in out.zipIdx do
        let i := a.source.last
        unless i + 1 < n do
          throw (IO.userError "来源末端之后没有一根")
        let readAtPrefix (m : Nat) := ((klineNormalize p (h.take m)).dropLast[j]?).map
          fun a => (a.range.lo, a.range.hi)
        let value := some (a.range.lo, a.range.hi)
        anchors := anchors + 1
        zeroDiff := zeroDiff + (if readAtPrefix (i+1) != value then 1 else 0)
        oneDiff := oneDiff + (if readAtPrefix (i+2) != value then 1 else 0)
        unless (readAtPrefix (i+1) == none) && ((klineNormalize p (h.take (i+2))).dropLast[j]? == some a) do
          throw (IO.userError "逐项落定窗口不符")
      for i in List.range n do
        let full := fm30SettledRangeAtEnd p h i
        dcZero := dcZero + 1
        dcZeroDiff := dcZeroDiff + (if fm30SettledRangeAtEnd p (h.take (i+1)) i != full then 1 else 0)
        if i + 1 < n then
          dcOne := dcOne + 1
          dcOneAbsent := dcOneAbsent + (if full.isNone then 1 else 0)
          dcOneDiff := dcOneDiff + (if fm30SettledRangeAtEnd p (h.take (i+2)) i != full then 1 else 0)
  unless anchors == zeroDiff ∧ oneDiff == 0 ∧ dcZeroDiff == anchors ∧ dcOneDiff == 0 do
    throw (IO.userError "延迟比较结果不符")
  IO.println s!"Fin {q}，初始向{if d == .up then "上" else "下"}，最大长度 {bound}，历史 {hs}，按项比较 {anchors}，零步差异 {zeroDiff}，一步差异 {oneDiff}，零步下标比较 {dcZero}（差异 {dcZeroDiff}），一步下标比较 {dcOne}（无值 {dcOneAbsent}，差异 {dcOneDiff}）。"

def main : IO Unit := do
  for q in [0, 1, 2, 3, 4] do
    for d in [Dir.up, Dir.down] do
      scan q d 5
LEAN
paths=( "$PWD"/.lake/build/lib/lean "$PWD"/.lake/packages/*/.lake/build/lib/lean )
LEAN_PATH=$(IFS=:; printf '%s' "${paths[*]}") \
  lean -DautoImplicit=false -DrelaxedAutoImplicit=false --run "$root/EnumerateSettled.lean"
