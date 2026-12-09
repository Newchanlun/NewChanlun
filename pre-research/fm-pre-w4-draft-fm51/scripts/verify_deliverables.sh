#!/usr/bin/env bash
set -euo pipefail

OUTDIR="/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm51"
STMTS="$OUTDIR/Fm51Stmts.lean"
WITS="$OUTDIR/Fm51Witnesses.lean"
REPO="/var/tmp/fm-pre-w4-draft-fm51/repo"

cd "$REPO"
# shellcheck disable=SC1091
source scripts/fm_env.sh
cd "$REPO/formal_math"

echo "=== 1. Typecheck Fm51Stmts.lean ==="
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.unusedVariables=true "$STMTS"

echo "=== 2. Typecheck Fm51Witnesses.lean (warningAsError) ==="
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.unusedVariables=true "$WITS"

echo "=== 3. Forbidden tokens & dash & ChanDyn scan ==="
if grep -En "native_decide|^axiom | unsafe |implemented_by|set_option|#eval|——|—" "$STMTS" "$WITS"; then
  echo "ERROR: forbidden token found!"
  exit 1
fi
if grep -En "import.*ChanDyn" "$STMTS" "$WITS"; then
  echo "ERROR: ChanDyn import found!"
  exit 1
fi
if grep -En "^\s*(by\s+)?(sorry|admit)\b|:= by sorry|:= by admit" "$WITS"; then
  echo "ERROR: sorry/admit found in Fm51Witnesses.lean!"
  exit 1
fi
echo "FORBIDDEN_SCAN_OK"

echo "=== 4. Duplicate declaration name check against mainline ==="
python3 - <<'PY'
import re, pathlib

repo = pathlib.Path("/var/tmp/fm-pre-w4-draft-fm51/repo/formal_math")
outdir = pathlib.Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm51")

def collect_decls(path, ns_default):
    decls = []
    ns = ns_default
    for line in path.read_text().splitlines():
        m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.]+)", line)
        if m_ns:
            ns = m_ns.group(1)
        m = re.match(r"^(?:def|abbrev|theorem|structure|inductive)\s+([A-Za-z0-9_']+)", line)
        if m:
            decls.append(f"{ns}.{m.group(1)}")
    return decls

new_stmts = collect_decls(outdir / "Fm51Stmts.lean", "")
new_wits = collect_decls(outdir / "Fm51Witnesses.lean", "")
print(f"Fm51Stmts decls: {len(new_stmts)} (theorems: {sum(1 for l in (outdir/'Fm51Stmts.lean').read_text().splitlines() if l.startswith('theorem '))})")
print(f"Fm51Witnesses decls: {len(new_wits)} (theorems: {sum(1 for l in (outdir/'Fm51Witnesses.lean').read_text().splitlines() if l.startswith('theorem '))})")

existing = set()
for p in list((repo / "Chan").rglob("*.lean")) + list((repo / "ChanTest").rglob("*.lean")):
    ns = ""
    for line in p.read_text().splitlines():
        m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.]+)", line)
        if m_ns:
            ns = m_ns.group(1)
        m = re.match(r"^(?:def|abbrev|theorem|structure|inductive)\s+([A-Za-z0-9_']+)", line)
        if m:
            existing.add(f"{ns}.{m.group(1)}")

dups = [d for d in new_stmts + new_wits if d in existing]
if dups:
    print("DUPLICATE DECLS:", dups)
    raise SystemExit(1)
print("NO_DUPLICATE_DECLS")
PY

echo "=== 5. Check axioms of all 20 theorems in Fm51Witnesses.lean ==="
TMPCHK="/tmp/check_fm51_wit_axioms.lean"
cp "$WITS" "$TMPCHK"
cat >> "$TMPCHK" <<'EOF'

#print axioms ChanTest.HypothesesWitnesses.wit_nonIdenticalTrading_sat
#print axioms ChanTest.HypothesesWitnesses.wit_inertiaHyp_violated
#print axioms ChanTest.HypothesesWitnesses.wit_symUnimodalBarGroupHyp_violated_and_odd_sat
#print axioms ChanTest.HypothesesWitnesses.wit_efficientPriceMarket_violated
#print axioms ChanTest.HypothesesWitnesses.wit_linearPullbackHyp_violated_all_params
#print axioms ChanTest.HypothesesWitnesses.wit_dynamicsHypBundle_sat
#print axioms ChanTest.HypothesesWitnesses.wit_drop_exhaustion_counterexample
#print axioms ChanTest.HypothesesWitnesses.wit_drop_pullback_zero_field
#print axioms ChanTest.HypothesesWitnesses.wit_drop_pullback_full_model
#print axioms ChanTest.HypothesesWitnesses.wit_linear_pullback_insufficient_for_crossing
#print axioms ChanTest.HypothesesWitnesses.wit_drop_divNow_separates_divReturnsToCenterHyp
#print axioms ChanTest.HypothesesWitnesses.wit_boundedTerm_drop_liveness
#print axioms ChanTest.HypothesesWitnesses.wit_boundedTerm_drop_stepsMonotone
#print axioms ChanTest.HypothesesWitnesses.wit_boundedTerm_drop_carryCapBridge
#print axioms ChanTest.HypothesesWitnesses.wit_quadratic_window_tight
#print axioms ChanTest.HypothesesWitnesses.wit_hypotheses_cross_without_core_hit
#print axioms ChanTest.HypothesesWitnesses.wit_fixed_inertia_needs_outward_velocity
#print axioms ChanTest.HypothesesWitnesses.wit_halfPeakArea_nonsym_counterexample
#print axioms ChanTest.HypothesesWitnesses.wit_stmts_premises_part1
#print axioms ChanTest.HypothesesWitnesses.wit_stmts_premises_part2
EOF
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false "$TMPCHK"
rm -f "$TMPCHK"

echo "=== 6. SHA-256 ==="
sha256sum "$STMTS" "$WITS"
