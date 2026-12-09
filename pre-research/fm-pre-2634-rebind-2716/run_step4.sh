#!/usr/bin/env bash
set -euo pipefail

REPO="/var/tmp/fm-pre-2634-rebind-2716/repo"
PACKAGES="/var/tmp/fm-pre-2634-rebind-2716/packages"
LOGDIR="/mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-2634-rebind-2716"

mkdir -p "$REPO/formal_math/.lake"
if [ ! -e "$REPO/formal_math/.lake/packages" ] && [ ! -L "$REPO/formal_math/.lake/packages" ]; then
  ln -s "$PACKAGES" "$REPO/formal_math/.lake/packages"
fi

entry="$REPO/formal_math/.lake/packages"
test -d "$entry/mathlib"
test "$(realpath "$entry")" = "$PACKAGES"
test "$(realpath "$entry/mathlib")" = "$PACKAGES/mathlib"
# Ensure no symlinks inside packages point back to golden source or /mnt/mac
bad_links=$(find "$PACKAGES" -type l -exec readlink -f {} + 2>/dev/null | grep -E '^(/mnt/mac|/Volumes/AgentStorage)' || true)
if [ -n "$bad_links" ]; then
  echo "ERROR: packages contains symlinks pointing outside OrbStack:"
  echo "$bad_links"
  exit 2
fi
echo "PACKAGES_OK realpath=$(realpath "$entry")"

cd "$REPO"
# Source fm_env.sh to get pinned toolchain v4.36.0
source scripts/fm_env.sh
export LEAN_NUM_THREADS=4
export MATHLIB_NO_CACHE_ON_UPDATE=1

echo "=== STEP 4A: lake build --wfail ChanLab ChanLabTools ==="
(cd "$REPO/formal_lab" && lake build --wfail ChanLab ChanLabTools) 2>&1 | tee "$LOGDIR/step4a-lake-build.log"
echo "STEP4A_EXIT=${PIPESTATUS[0]}"

echo "=== STEP 4B: lab.py admit --check ==="
before_sha=$(sha256sum "$REPO/formal_lab/ledger.jsonl" | awk '{print $1}')
python3 -I "$REPO/formal_lab/tools/lab.py" admit --check 2>&1 | tee "$LOGDIR/step4b-admit-check.log"
admit_rc=${PIPESTATUS[0]}
after_sha=$(sha256sum "$REPO/formal_lab/ledger.jsonl" | awk '{print $1}')
git_status=$(git -C "$REPO" status --porcelain formal_lab/ledger.jsonl)
echo "STEP4B_EXIT=$admit_rc LEDGER_BEFORE=$before_sha LEDGER_AFTER=$after_sha GIT_STATUS=$git_status"
test "$admit_rc" -eq 0
test "$before_sha" = "$after_sha"
test -z "$git_status"

echo "=== STEP 4C: print axioms ==="
cat <<'EOF' > /var/tmp/fm-pre-2634-rebind-2716/check_axioms.lean
import ChanLab.Proved.Tower.LiveTail
import ChanLab.Proved.Tower.BlockLengthBounds

#print axioms ChanLab.Tower.zigzag_liveConfirmedRow_stable_of_extendsLastSeg
#print axioms ChanLab.Tower.zigzag_upgrade_block_length_le_19
EOF
(cd "$REPO/formal_lab" && lake env lean /var/tmp/fm-pre-2634-rebind-2716/check_axioms.lean) 2>&1 | tee "$LOGDIR/step4c-axioms.log"
echo "STEP4C_EXIT=${PIPESTATUS[0]}"
