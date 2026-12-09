#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=4
export MATHLIB_NO_CACHE_ON_UPDATE=1
OUTBASE=/var/tmp/fm-pre-2634-verify-2687-r4
LOGDIR=/Volumes/AgentStorage/fm/tmp/fm-pre-2634-verify-2687-r4

cd "$OUTBASE/repo"
source scripts/fm_env.sh

echo "=== 1. load tower.json (24 items) ==="
python3 -I -c "
import importlib.util, pathlib
spec = importlib.util.spec_from_file_location('sm_mine', pathlib.Path('formal_lab/tools/sm_mine.py'))
m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
rows = m.load_local(pathlib.Path('formal_lab/tools/smallmodel/tower.json'))
print('TOWER_COUNT', len(rows))
assert len(rows) == 24
"

echo "=== 2. lab.py admit --check ==="
python3 -I formal_lab/tools/lab.py admit --check | tee "$LOGDIR/admit_check.log"

echo "=== 3. sm.py selftest ==="
python3 -I formal_lab/tools/sm.py selftest | tee "$LOGDIR/selftest.log"

echo "=== 4. head_sha mine --len 7..7 --local tower.json ==="
rm -rf "$OUTBASE/out-head-7"
python3 -I formal_lab/tools/sm.py mine \
  --len 7..7 \
  --local formal_lab/tools/smallmodel/tower.json \
  --import ChanLab.Proved.Tower.RowInvariance \
  --out "$OUTBASE/out-head-7" | tee "$LOGDIR/mine_head_7.log"

echo "=== 5. head_sha mine --len 3..6 (default) ==="
rm -rf "$OUTBASE/out-head-36"
python3 -I formal_lab/tools/sm.py mine \
  --len 3..6 \
  --out "$OUTBASE/out-head-36" | tee "$LOGDIR/mine_head_36.log"
