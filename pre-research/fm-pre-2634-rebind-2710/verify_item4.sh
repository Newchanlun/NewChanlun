#!/usr/bin/env bash
set -euo pipefail

REPO="/var/tmp/fm-pre-2634-rebind-2710/repo"
PACKAGES="$REPO/formal_math/.lake/packages"

echo "=== CHECK PACKAGES REALPATH ==="
test -d "$PACKAGES/mathlib"
test "$(realpath "$PACKAGES")" = "$PACKAGES"
test "$(realpath "$PACKAGES/mathlib")" = "$PACKAGES/mathlib"
echo "packages realpath OK: $PACKAGES"

echo "=== CHMOD U+W ON PACKAGES COPY ==="
find "$PACKAGES" \( -type d -o -type f \) -exec chmod u+w {} +
echo "chmod u+w OK"

cd "$REPO"
echo "=== SOURCE scripts/fm_env.sh ==="
source scripts/fm_env.sh
export LEAN_NUM_THREADS=4
export MATHLIB_NO_CACHE_ON_UPDATE=1

echo "=== STEP 4A: lake build --wfail ChanLab ChanLabTools ==="
(cd "$REPO/formal_lab" && lake build --wfail ChanLab ChanLabTools)
echo "STEP 4A EXIT: 0"

echo "=== STEP 4B: lab.py admit --check ==="
python3 -I "$REPO/formal_lab/tools/lab.py" admit --check
echo "STEP 4B EXIT: 0"

echo "=== STEP 4B-2: check ledger.jsonl unmodified ==="
git -C "$REPO" diff --stat -- formal_lab/ledger.jsonl
git -C "$REPO" status --porcelain -- formal_lab/ledger.jsonl

echo "=== STEP 4C: #print axioms ChanLab.Tower.widerConfirmedRow_mapEmb ==="
(cd "$REPO/formal_lab" && printf 'import ChanLab.Proved.Tower.WiderInvariance\n#print axioms ChanLab.Tower.widerConfirmedRow_mapEmb\n' | lake env lean --stdin)
echo "STEP 4C EXIT: 0"
