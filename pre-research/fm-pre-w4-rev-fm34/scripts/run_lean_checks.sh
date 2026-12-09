#!/usr/bin/env bash
set -euo pipefail

REPO="/var/tmp/fm-pre-w4-rev-fm34/repo"
SCRATCH="/var/tmp/fm-pre-w4-rev-fm34/scratch_checks"
OUT="/mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm34"

mkdir -p "$SCRATCH"

cd "$REPO"
source scripts/fm_env.sh
cd formal_math

echo "=== 1. Typecheck Fm34Stmts.lean (18 theorems) ==="
lake env lean "$OUT/Fm34Stmts.lean" 2>&1 | tee "$OUT/logs/typecheck_stmts.log"

echo "=== 2. Typecheck Fm34Witnesses.lean (12 witnesses) ==="
lake env lean "$OUT/Fm34Witnesses.lean" 2>&1 | tee "$OUT/logs/typecheck_witnesses.log"

echo "=== 3. Check #print axioms on all 12 witnesses ==="
cat "$OUT/Fm34Witnesses.lean" > "$SCRATCH/WitnessesAxioms.lean"
cat >> "$SCRATCH/WitnessesAxioms.lean" <<'EOF'

section AxiomAudit
open ChanTest.BaseInstanceWitnesses
#print axioms segmentBase_not_zigzag_all_configs
#print axioms raw_priceRuns_without_normalize_not_zigzag
#print axioms klineOverlapBase_adjacent_spans_overlap
#print axioms fourBases_empty_on_flat_inputs
#print axioms fourBases_nonempty_alternating_witnesses
#print axioms same_bars_nonempty_segment_vs_fractal_kline_levels
#print axioms same_ticks_three_bases_three_levels
#print axioms baseLevel_atMost_witness
#print axioms fourBases_core_instantiation_witnesses
#print axioms proxy_macdSeq_leadPulse_separates_k2_k5
#print axioms proxy_macdSeq_sig1_hist_zero_boundary
#print axioms proxy_macdSeq_single_impulse_cancels_dif_at_2_5
end AxiomAudit
EOF
lake env lean "$SCRATCH/WitnessesAxioms.lean" 2>&1 | tee "$OUT/logs/witnesses_axioms.log"

echo "=== 4. Trivial tactic probes on appended proxy_fine_macd_ne_coarse_macd ==="
: > "$OUT/logs/trivial_probes.log"
for tac in rfl decide simp omega grind aesop; do
  cat > "$SCRATCH/Probe_${tac}.lean" <<EOF
import Chan.Proxy.Macd

namespace ProbeCheck
open Chan.Proxy

def coarseClose (k : Nat) (price : Nat → ℚ) : Nat → ℚ :=
  fun m => price (k * m + (k - 1))

theorem proxy_fine_macd_ne_coarse_macd (k : Nat) (hk : 2 ≤ k)
    (fast slow sig : ℕ+) (hOrder : fast < slow) (q : MacdParams) :
    ¬ ∀ price : ℕ → ℚ, ∀ m : ℕ,
      macdSeq (MacdParams.firstValue fast slow sig hOrder) price (k * m + (k - 1)) =
        macdSeq q (coarseClose k price) m := by
  ${tac}

end ProbeCheck
EOF
  echo "--- tactic: ${tac} ---" | tee -a "$OUT/logs/trivial_probes.log"
  if lake env lean "$SCRATCH/Probe_${tac}.lean" >> "$OUT/logs/trivial_probes.log" 2>&1; then
    echo "RESULT ${tac}: SUCCEEDED" | tee -a "$OUT/logs/trivial_probes.log"
  else
    echo "RESULT ${tac}: FAILED (expected)" | tee -a "$OUT/logs/trivial_probes.log"
  fi
done

echo "=== 5. Independent check: 4 instance apps + 4 deleted bridges + derivation of appended stmt ==="
cat > "$SCRATCH/IndepVerify.lean" <<'EOF'
import Chan.Defs.Base.Instance
import Chan.Defs.Level.CarryNine
import Chan.Proofs.AltBasics
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.LivenessBasics
import Chan.Proxy.Macd

namespace IndepVerify
open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level Chan.Defs.Limits
open Chan.Proofs.AltBasics Chan.Proofs.CanonicalTower Chan.Proofs.LivenessBasics
open Chan.Proxy

universe u
variable {P : Type u} [LinearOrder P]

-- Verify the 4 deleted theorems are literal 1-term specializations of mainline AltSeq theorems
theorem del1 {tag : BaseTag} (b : BaseInterface tag P)
    (p : CarryNineParams) (dir : CoarseDirPolicy) (x : b.Input) :
    ∃ a : LocalCanonicalDecomp (carryNineRule p) dir (b.build x).seq,
      ∀ c : LocalCanonicalDecomp (carryNineRule p) dir (b.build x).seq, a = c :=
  localCanonical_carry_param_eq p

theorem del2 {A : Type} [LinearOrder A] {tag : BaseTag}
    (b : BaseInterface tag A) (dir : CoarseDirPolicy) (x : b.Input) :
    ∃ a : LocalCanonicalDecomp noCapRule dir (b.build x).seq,
      ∀ c : LocalCanonicalDecomp noCapRule dir (b.build x).seq, a = c :=
  localCanonical_nocap_eq

theorem del3 {tag : BaseTag} (b : BaseInterface tag P)
    {rule : BlockRule.{u}} {dir : CoarseDirPolicy} (x : b.Input)
    (t : LevelTower rule dir (b.build x).seq)
    (hvalid : ValidDecomp t = true) (hmin : MinThree rule)
    (hne : 0 < t.partition.rows.length) :
    3 ^ t.partition.rows.length ≤ (b.build x).seq.items.length :=
  three_pow_rows_le t hvalid hmin hne

theorem del4 {tag : BaseTag} (b : BaseInterface tag P)
    (x : b.Input) {i j : Nat} {a c : Seg P}
    (ha : (b.build x).seq.items[i]? = some a)
    (hc : (b.build x).seq.items[j]? = some c) :
    a.dir = c.dir ↔ i % 2 = j % 2 :=
  altSeq_dir_eq_iff_parity _ ha hc

-- Verify the 4 instance-application theorems stand independently without the 4 deleted bridges
theorem inst1 (policy : InitIncludePolicy) (r : PenRule)
    (start : Nat) (cfg : SegRuleConfig) (p : CarryNineParams) (dir : CoarseDirPolicy)
    (xs : List (Bar P)) :
    ∃ a : LocalCanonicalDecomp (carryNineRule p) dir ((segmentBase policy r start cfg).build xs).seq,
      ∀ c : LocalCanonicalDecomp (carryNineRule p) dir ((segmentBase policy r start cfg).build xs).seq,
        a = c :=
  localCanonical_carry_param_eq p

theorem inst2 (policy : InitIncludePolicy)
    (p : CarryNineParams) (dir : CoarseDirPolicy) (xs : List (Bar P)) :
    ∃ a : LocalCanonicalDecomp (carryNineRule p) dir ((fractalDirectBase policy).build xs).seq,
      ∀ c : LocalCanonicalDecomp (carryNineRule p) dir ((fractalDirectBase policy).build xs).seq,
        a = c :=
  localCanonical_carry_param_eq p

theorem inst3 (policy : InitIncludePolicy)
    (p : CarryNineParams) (dir : CoarseDirPolicy) (xs : List (Bar P)) :
    ∃ a : LocalCanonicalDecomp (carryNineRule p) dir ((klineOverlapBase policy).build xs).seq,
      ∀ c : LocalCanonicalDecomp (carryNineRule p) dir ((klineOverlapBase policy).build xs).seq,
        a = c :=
  localCanonical_carry_param_eq p

theorem inst4 (p : CarryNineParams) (dir : CoarseDirPolicy)
    (ts : (tickBase (P := P)).Input) :
    ∃ a : LocalCanonicalDecomp (carryNineRule p) dir (tickBase.build ts).seq,
      ∀ c : LocalCanonicalDecomp (carryNineRule p) dir (tickBase.build ts).seq,
        a = c :=
  localCanonical_carry_param_eq p

-- Verify boundary counterexamples for k = 0 and k = 1 on proxy_fine_macd_ne_coarse_macd
def coarseClose (k : Nat) (price : Nat → ℚ) : Nat → ℚ :=
  fun m => price (k * m + (k - 1))

theorem k1_counterexample (fast slow sig : ℕ+) (hOrder : fast < slow) :
    ∃ q : MacdParams, ∀ price : ℕ → ℚ, ∀ m : ℕ,
      macdSeq (MacdParams.firstValue fast slow sig hOrder) price (1 * m + (1 - 1)) =
        macdSeq q (coarseClose 1 price) m := by
  refine ⟨MacdParams.firstValue fast slow sig hOrder, fun price m => ?_⟩
  have hcc : coarseClose 1 price = price := by
    funext n
    simp [coarseClose]
  simp [hcc]

-- Verify unused imports check: can Fm34Stmts.revised.lean compile without AltBasics & LivenessBasics?
end IndepVerify
EOF
lake env lean "$SCRATCH/IndepVerify.lean" 2>&1 | tee "$OUT/logs/indep_verify.log"

echo "=== 6. Check if AltBasics and LivenessBasics are unused in Fm34Stmts.lean ==="
sed -e '/public import Chan\.Proofs\.AltBasics/d' \
    -e '/public import Chan\.Proofs\.LivenessBasics/d' \
    -e 's/open Chan\.Proofs\.AltBasics Chan\.Proofs\.CanonicalTower Chan\.Proofs\.LivenessBasics/open Chan.Proofs.CanonicalTower/' \
    "$OUT/Fm34Stmts.lean" > "$SCRATCH/Fm34Stmts_minImports.lean"
lake env lean "$SCRATCH/Fm34Stmts_minImports.lean" 2>&1 | tee "$OUT/logs/min_imports_check.log"
