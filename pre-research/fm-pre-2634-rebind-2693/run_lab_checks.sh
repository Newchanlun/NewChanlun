#!/usr/bin/env bash
set -euo pipefail

REPO=/var/tmp/fm-pre-2634-rebind-2693/repo
PACKAGES=/var/tmp/fm-pre-2634-rebind-2693/packages
OUT=/Volumes/AgentStorage/fm/tmp/fm-pre-2634-rebind-2693

mkdir -p "$REPO/formal_math/.lake"
if [ ! -e "$REPO/formal_math/.lake/packages" ] && [ ! -L "$REPO/formal_math/.lake/packages" ]; then
  ln -s "$PACKAGES" "$REPO/formal_math/.lake/packages"
fi

ENTRY="$REPO/formal_math/.lake/packages"
test -d "$ENTRY/mathlib"
test "$(realpath "$ENTRY")" = "$PACKAGES"
test "$(realpath "$ENTRY/mathlib")" = "$PACKAGES/mathlib"
echo "PACKAGES_REALPATH_OK: $(realpath "$ENTRY")"

cd "$REPO"
source scripts/fm_env.sh
export LEAN_NUM_THREADS=4
export MATHLIB_NO_CACHE_ON_UPDATE=1

LEDGER_BEFORE=$(sha256sum formal_lab/ledger.jsonl | awk '{print $1}')
echo "LEDGER_SHA256_BEFORE=$LEDGER_BEFORE"

echo "=== STEP 4A: lake build --wfail ChanLab ChanLabTools ==="
(cd "$REPO/formal_lab" && lake build --wfail ChanLab ChanLabTools) 2>&1 | tee "$OUT/lake_build.log"
BUILD_RC=${PIPESTATUS[0]}
echo "LAKE_BUILD_RC=$BUILD_RC"
test "$BUILD_RC" -eq 0

echo "=== STEP 4B: lab.py admit --check ==="
python3 -I formal_lab/tools/lab.py admit --check 2>&1 | tee "$OUT/lab_admit_check.log"
ADMIT_RC=${PIPESTATUS[0]}
echo "LAB_ADMIT_CHECK_RC=$ADMIT_RC"
test "$ADMIT_RC" -eq 0

LEDGER_AFTER=$(sha256sum formal_lab/ledger.jsonl | awk '{print $1}')
echo "LEDGER_SHA256_AFTER=$LEDGER_AFTER"
test "$LEDGER_BEFORE" = "$LEDGER_AFTER"
git status --porcelain > "$OUT/git_status_after_admit.log"
echo "GIT_STATUS_LINES=$(wc -l < "$OUT/git_status_after_admit.log")"

echo "=== STEP 4C: print axioms ==="
(cd "$REPO/formal_lab" && lake env lean "$OUT/check_axioms.lean") 2>&1 | tee "$OUT/axioms.log"
AXIOMS_RC=${PIPESTATUS[0]}
echo "AXIOMS_RC=$AXIOMS_RC"
test "$AXIOMS_RC" -eq 0
