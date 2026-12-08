#!/usr/bin/env bash
set -euo pipefail
REPO=/var/tmp/fm-pre-2634-verify-2687-r2/repo
WT=/var/tmp/fm-pre-2634-verify-2687-r2/wt-new-base

# 1. Run default mine on new_head
cd "$REPO"
source scripts/fm_env.sh
export LEAN_NUM_THREADS=4
rm -rf /var/tmp/fm-pre-2634-verify-2687-r2/out-item6-head
python3 -I formal_lab/tools/sm.py mine --len 3..6 --out /var/tmp/fm-pre-2634-verify-2687-r2/out-item6-head

# 2. Prepare and build wt-new-base, then run default mine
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
rm -rf /var/tmp/fm-pre-2634-verify-2687-r2/out-item6-base
python3 -I formal_lab/tools/sm.py mine --len 3..6 --out /var/tmp/fm-pre-2634-verify-2687-r2/out-item6-base

# 3. Compare outputs
python3 -I /mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-2634-verify-2687-r2/scripts/item6_compare.py
