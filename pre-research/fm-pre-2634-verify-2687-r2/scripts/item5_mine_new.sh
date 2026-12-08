#!/usr/bin/env bash
set -euo pipefail
cd /var/tmp/fm-pre-2634-verify-2687-r2/repo
source scripts/fm_env.sh
export LEAN_NUM_THREADS=4
rm -rf /var/tmp/fm-pre-2634-verify-2687-r2/out-item5-new
python3 -I formal_lab/tools/sm.py mine \
  --len 7..7 \
  --local formal_lab/tools/smallmodel/tower.json \
  --import ChanLab.Proved.Tower.RowInvariance \
  --out /var/tmp/fm-pre-2634-verify-2687-r2/out-item5-new
sha256sum /var/tmp/fm-pre-2634-verify-2687-r2/out-item5-new/objects.tsv
