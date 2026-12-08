#!/usr/bin/env bash
set -euo pipefail
BASE=/var/tmp/fm-pre-2634-verify-2687-r3
REPO=$BASE/repo
WT=$BASE/wt-31054bfa
OUT_HEAD=$BASE/item4-head
OUT_OLD=$BASE/item4-31054bfa

rm -rf "$OUT_HEAD" "$OUT_OLD"

# 1. Run on new_head
cd "$REPO"
source scripts/fm_env.sh
export LEAN_NUM_THREADS=4
export MATHLIB_NO_CACHE_ON_UPDATE=1
python3 -I formal_lab/tools/sm.py mine \
  --len 7..7 \
  --local formal_lab/tools/smallmodel/tower.json \
  --import ChanLab.Proved.Tower.RowInvariance \
  --out "$OUT_HEAD"

# 2. Prepare worktree for 31054bfa06205363ff2f7d9f4ce2d596ac1639a3
if [ ! -d "$WT" ]; then
  git -C "$REPO" worktree add --detach "$WT" 31054bfa06205363ff2f7d9f4ce2d596ac1639a3
fi
mkdir -p "$WT/formal_math/.lake"
if [ ! -L "$WT/formal_math/.lake/packages" ]; then
  ln -s "$BASE/packages" "$WT/formal_math/.lake/packages"
fi
test "$(realpath "$WT/formal_math/.lake/packages")" = "$BASE/packages"
test "$(realpath "$WT/formal_math/.lake/packages/mathlib")" = "$BASE/packages/mathlib"

cd "$WT"
source scripts/fm_env.sh
export LEAN_NUM_THREADS=4
export MATHLIB_NO_CACHE_ON_UPDATE=1
(cd formal_lab && lake build --wfail ChanLab ChanLabTools)
python3 -I formal_lab/tools/sm.py mine \
  --len 7..7 \
  --local formal_lab/tools/smallmodel/tower.json \
  --import ChanLab.Proved.Tower.RowInvariance \
  --out "$OUT_OLD"

# 3. Byte-for-byte comparison
cmp -s "$OUT_HEAD/objects.tsv" "$OUT_OLD/objects.tsv"
echo "CMP_OK"
sha256sum "$OUT_HEAD/objects.tsv" "$OUT_OLD/objects.tsv"
