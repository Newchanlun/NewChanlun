#!/usr/bin/env bash
set -euo pipefail

TC="/home/silencehan/.elan/toolchains/leanprover--lean4---v4.36.0/bin"
unset LEAN_SYSROOT
export PATH="${TC}:${PATH}"

WS="/var/tmp/fm-pre-w4-rev-fm25/formal_math"
SCRATCH="${WS}/ScratchRev"
LOGS="/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm25/logs"
mkdir -p "$SCRATCH" "$LOGS"

cd "$WS"

cat > "${SCRATCH}/ProbeBase.lean" << 'EOF'
module

public import Chan.Defs.Signal.RhythmTimeline
public import Chan.Proofs.DirectionReadersStructure

public section

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal
open Chan.Proofs.DirectionReadersStructure

def StructuralCompletenessR1 {P : Type} [LinearOrder P] (d : Decomposition P) : Prop :=
  ∀ b ∈ d.ledger.completed, classifyTrend b ≠ none →
    ∀ e, (e = b.first ∨ e = b.stop) → d.marks.head? ≠ some e →
      ∃ o d', d.reorigin? o = some d' ∧ ∃ (judge : StrengthJudge P) (side : Dir),
        firstPoint d' judge side e = true ∨ (secondStrength? d' judge side e).isSome = true ∨
        thirdPoint d' side e = true ∨ oscillationPoint d' side e = true

def StructuralCompletenessR2 {P : Type} [LinearOrder P] (d : Decomposition P) : Prop :=
  ∀ b ∈ d.ledger.completed, classifyTrend b ≠ none →
    ∃ d' : Decomposition P, d'.steps = d.steps ∧ ∃ (judge : StrengthJudge P) (side : Dir),
      firstPoint d' judge side b.stop = true ∨ (secondStrength? d' judge side b.stop).isSome = true ∨
      thirdPoint d' side b.stop = true ∨ oscillationPoint d' side b.stop = true
EOF

SUMMARY="${LOGS}/probe_additions.tsv"
printf "theorem\ttactic\tstatus\tfirst_error\n" > "$SUMMARY"

for thm in structuralCompletenessR1_false structuralCompletenessR2_false strongest_thirdPoint_on_extended_view; do
  for tac in rfl decide simp omega grind aesop; do
    f="${SCRATCH}/Probe_${thm}_${tac}.lean"
    cat "${SCRATCH}/ProbeBase.lean" > "$f"
    if [ "$thm" = "structuralCompletenessR1_false" ]; then
      cat >> "$f" << EOF
theorem structuralCompletenessR1_false :
    ∃ d : Decomposition ℤ, ¬ StructuralCompletenessR1 d := by
  ${tac}
EOF
    elif [ "$thm" = "structuralCompletenessR2_false" ]; then
      cat >> "$f" << EOF
theorem structuralCompletenessR2_false :
    ∃ d : Decomposition ℤ, ¬ StructuralCompletenessR2 d := by
  ${tac}
EOF
    else
      cat >> "$f" << EOF
theorem strongest_thirdPoint_on_extended_view {P : Type} [LinearOrder P]
    (d d' : Decomposition P) (judge : StrengthJudge P) (side : Dir) (cut : Nat)
    (z z' : Center P) (c rebound test : Seg P)
    (h : secondStrength? d judge side cut = some .strongest)
    (hz : d.recent 0 (cut - 2) = some z)
    (hsteps : d'.steps = d.steps)
    (hz' : d'.recent d'.origin cut = some z')
    (hstart : z'.start = z.start) (hstop : z'.stop + 1 = cut)
    (hc : d.steps[cut - 3]? = some c) (hr : d.steps[cut - 2]? = some rebound)
    (ht : d.steps[cut - 1]? = some test)
    (hcr : c.exit = rebound.entry) (hrt : rebound.exit = test.entry) :
    thirdPoint d' side cut = true := by
  ${tac}
EOF
    fi
    if out=$(lake env lean "$f" 2>&1); then
      printf "%s\t%s\tPASSED\t-\n" "$thm" "$tac" >> "$SUMMARY"
    else
      err=$(echo "$out" | grep -m1 "error:" | tr '\t' ' ' || echo "$out" | head -n1 | tr '\t' ' ')
      printf "%s\t%s\tFAILED\t%s\n" "$thm" "$tac" "$err" >> "$SUMMARY"
    fi
  done
done

cat "$SUMMARY"
