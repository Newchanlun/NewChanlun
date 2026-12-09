#!/usr/bin/env bash
set -uo pipefail

REPO="/var/tmp/fm-pre-2634-rebind-2706/repo"
LOG_DIR="/mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-2634-rebind-2706"
LOG="$LOG_DIR/item4_build_admit_axioms.log"

exec > >(tee "$LOG") 2>&1

cd "$REPO" || exit 1
source scripts/fm_env.sh
export LEAN_NUM_THREADS=4
export MATHLIB_NO_CACHE_ON_UPDATE=1

echo "=== PRE-CHECK PACKAGES REALPATH ==="
realpath formal_math/.lake/packages
realpath formal_math/.lake/packages/mathlib

echo ""
echo "=== STEP 4A: lake build --wfail ChanLab ChanLabTools ==="
(cd formal_lab && lake build --wfail ChanLab ChanLabTools)
RC_BUILD=$?
echo "lake_build_exit=$RC_BUILD"

echo ""
echo "=== STEP 4B: lab.py admit --check ==="
LEDGER_SHA_BEFORE=$(sha256sum formal_lab/ledger.jsonl | awk '{print $1}')
python3 -I formal_lab/tools/lab.py admit --check
RC_ADMIT=$?
LEDGER_SHA_AFTER=$(sha256sum formal_lab/ledger.jsonl | awk '{print $1}')
echo "admit_check_exit=$RC_ADMIT"
echo "ledger_sha_before=$LEDGER_SHA_BEFORE"
echo "ledger_sha_after=$LEDGER_SHA_AFTER"
echo "ledger_unchanged=$([ "$LEDGER_SHA_BEFORE" = "$LEDGER_SHA_AFTER" ] && echo YES || echo NO)"
git status --short formal_lab/ledger.jsonl

echo ""
echo "=== STEP 4C: #print axioms ==="
AXIOMS_FILE="/var/tmp/fm-pre-2634-rebind-2706/check_axioms.lean"
cat > "$AXIOMS_FILE" <<'LEAN'
import ChanLab.Proved.Tower.SettledConfirm
#print axioms ChanLab.Tower.settled_stable_of_isSettledOrdinary
#print axioms ChanLab.Tower.settledConfirmedCuts_stable
LEAN

(cd formal_lab && lake env lean "$AXIOMS_FILE")
RC_AXIOMS=$?
echo "axioms_check_exit=$RC_AXIOMS"
