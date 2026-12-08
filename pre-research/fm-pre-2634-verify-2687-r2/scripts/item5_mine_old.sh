#!/usr/bin/env bash
set -euo pipefail
WT=/var/tmp/fm-pre-2634-verify-2687-r2/wt-31054bfa06
REPO=/var/tmp/fm-pre-2634-verify-2687-r2/repo
mkdir -p "$WT/formal_math/.lake"
if [ ! -e "$WT/formal_math/.lake/packages" ]; then
  ln -s /var/tmp/fm-pre-2634-verify-2687-r2/packages "$WT/formal_math/.lake/packages"
fi
if [ ! -e "$WT/formal_math/.lake/build" ]; then
  cp -a --reflink=auto "$REPO/formal_math/.lake/build" "$WT/formal_math/.lake/build"
fi
cd "$WT"
source scripts/fm_env.sh
export LEAN_NUM_THREADS=4
export MATHLIB_NO_CACHE_ON_UPDATE=1
test "$(realpath formal_math/.lake/packages)" = "/var/tmp/fm-pre-2634-verify-2687-r2/packages"
(cd formal_lab && lake build --wfail ChanLab ChanLabTools)
rm -rf /var/tmp/fm-pre-2634-verify-2687-r2/out-item5-old
python3 -I formal_lab/tools/sm.py mine \
  --len 7..7 \
  --local formal_lab/tools/smallmodel/tower.json \
  --import ChanLab.Proved.Tower.RowInvariance \
  --out /var/tmp/fm-pre-2634-verify-2687-r2/out-item5-old
sha256sum /var/tmp/fm-pre-2634-verify-2687-r2/out-item5-old/objects.tsv
cmp /var/tmp/fm-pre-2634-verify-2687-r2/out-item5-new/objects.tsv /var/tmp/fm-pre-2634-verify-2687-r2/out-item5-old/objects.tsv
echo "ITEM5_OBJECTS_CMP_OK"
