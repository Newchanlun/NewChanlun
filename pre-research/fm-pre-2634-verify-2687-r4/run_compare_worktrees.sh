#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=4
export MATHLIB_NO_CACHE_ON_UPDATE=1

OUTBASE=/var/tmp/fm-pre-2634-verify-2687-r4
LOGDIR=/Volumes/AgentStorage/fm/tmp/fm-pre-2634-verify-2687-r4
PACKAGES="$OUTBASE/packages"
REPO="$OUTBASE/repo"

# 1. 创建 wt-31054 工作树并跑 mine --len 7..7 --local tower.json
echo "=== Setup wt-31054 ==="
if [ ! -d "$OUTBASE/wt-31054" ]; then
  git -C "$REPO" worktree add --detach "$OUTBASE/wt-31054" 31054bfa06205363ff2f7d9f4ce2d596ac1639a3
fi
mkdir -p "$OUTBASE/wt-31054/formal_math/.lake"
ln -sfn "$PACKAGES" "$OUTBASE/wt-31054/formal_math/.lake/packages"
if [ -d "$REPO/formal_math/.lake/build" ] && [ ! -d "$OUTBASE/wt-31054/formal_math/.lake/build" ]; then
  cp -a "$REPO/formal_math/.lake/build" "$OUTBASE/wt-31054/formal_math/.lake/build"
fi
if [ -d "$REPO/formal_math/.lake/config" ] && [ ! -d "$OUTBASE/wt-31054/formal_math/.lake/config" ]; then
  cp -a "$REPO/formal_math/.lake/config" "$OUTBASE/wt-31054/formal_math/.lake/config"
fi

(
  cd "$OUTBASE/wt-31054"
  source scripts/fm_env.sh
  test "$(realpath formal_math/.lake/packages)" = "$PACKAGES"
  test "$(realpath formal_math/.lake/packages/mathlib)" = "$PACKAGES/mathlib"
  rm -rf "$OUTBASE/out-31054-7"
  python3 -I formal_lab/tools/sm.py mine \
    --len 7..7 \
    --local formal_lab/tools/smallmodel/tower.json \
    --import ChanLab.Proved.Tower.RowInvariance \
    --out "$OUTBASE/out-31054-7"
) | tee "$LOGDIR/mine_31054_7.log"

echo "=== Compare objects.tsv (head_sha vs 31054bfa06, len 7..7) ==="
cmp "$OUTBASE/out-head-7/objects.tsv" "$OUTBASE/out-31054-7/objects.tsv"
sha256sum "$OUTBASE/out-head-7/objects.tsv" "$OUTBASE/out-31054-7/objects.tsv"

# 2. 创建 wt-base 工作树并跑 mine --len 3..6（不传新选项）
echo "=== Setup wt-base ==="
if [ ! -d "$OUTBASE/wt-base" ]; then
  git -C "$REPO" worktree add --detach "$OUTBASE/wt-base" e5cc437a8884bdab33d85c76bb1093618b98c27f
fi
mkdir -p "$OUTBASE/wt-base/formal_math/.lake"
ln -sfn "$PACKAGES" "$OUTBASE/wt-base/formal_math/.lake/packages"
if [ -d "$REPO/formal_math/.lake/build" ] && [ ! -d "$OUTBASE/wt-base/formal_math/.lake/build" ]; then
  cp -a "$REPO/formal_math/.lake/build" "$OUTBASE/wt-base/formal_math/.lake/build"
fi
if [ -d "$REPO/formal_math/.lake/config" ] && [ ! -d "$OUTBASE/wt-base/formal_math/.lake/config" ]; then
  cp -a "$REPO/formal_math/.lake/config" "$OUTBASE/wt-base/formal_math/.lake/config"
fi

(
  cd "$OUTBASE/wt-base"
  source scripts/fm_env.sh
  test "$(realpath formal_math/.lake/packages)" = "$PACKAGES"
  test "$(realpath formal_math/.lake/packages/mathlib)" = "$PACKAGES/mathlib"
  rm -rf "$OUTBASE/out-base-36"
  python3 -I formal_lab/tools/sm.py mine \
    --len 3..6 \
    --out "$OUTBASE/out-base-36"
) | tee "$LOGDIR/mine_base_36.log"

echo "=== Compare default mine --len 3..6 (head_sha vs base_sha) ==="
for fn in objects.tsv always.json classes.json Candidates.lean candidates.jsonl; do
  cmp "$OUTBASE/out-head-36/$fn" "$OUTBASE/out-base-36/$fn"
  echo "BYTE_EQUAL $fn"
done

python3 -I -c "
import json, pathlib
a = pathlib.Path('$OUTBASE/out-head-36/basis.jsonl').read_text(encoding='utf-8').splitlines()
b = pathlib.Path('$OUTBASE/out-base-36/basis.jsonl').read_text(encoding='utf-8').splitlines()
assert len(a) == len(b), f'line count mismatch: {len(a)} vs {len(b)}'
for idx, (la, lb) in enumerate(zip(a, b)):
    ja, jb = json.loads(la), json.loads(lb)
    ja.pop('probe_ms', None)
    jb.pop('probe_ms', None)
    assert ja == jb, f'line {idx} differs:\n  head={ja}\n  base={jb}'
print(f'BASIS_EQUAL lines={len(a)}')
"
