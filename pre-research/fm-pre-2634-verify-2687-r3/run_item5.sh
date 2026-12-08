#!/usr/bin/env bash
set -euo pipefail
BASE=/var/tmp/fm-pre-2634-verify-2687-r3
REPO=$BASE/repo
WT=$BASE/wt-base
OUT_HEAD=$BASE/item5-head
OUT_BASE=$BASE/item5-base

rm -rf "$OUT_HEAD" "$OUT_BASE"

# 1. Run on new_head
cd "$REPO"
source scripts/fm_env.sh
export LEAN_NUM_THREADS=4
export MATHLIB_NO_CACHE_ON_UPDATE=1
python3 -I formal_lab/tools/sm.py mine --len 3..6 --out "$OUT_HEAD"

# 2. Prepare worktree for new_base (e5cc437a8884bdab33d85c76bb1093618b98c27f)
if [ ! -d "$WT" ]; then
  git -C "$REPO" worktree add --detach "$WT" e5cc437a8884bdab33d85c76bb1093618b98c27f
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
python3 -I formal_lab/tools/sm.py mine --len 3..6 --out "$OUT_BASE"

# 3. Compare exact files and basis.jsonl without probe_ms
for f in objects.tsv always.json classes.json Candidates.lean candidates.jsonl; do
  cmp -s "$OUT_HEAD/$f" "$OUT_BASE/$f"
  echo "EXACT_MATCH $f"
done

python3 -I - "$OUT_HEAD/basis.jsonl" "$OUT_BASE/basis.jsonl" <<'PY'
import json, sys
from pathlib import Path

a_lines = Path(sys.argv[1]).read_text(encoding="utf-8").splitlines()
b_lines = Path(sys.argv[2]).read_text(encoding="utf-8").splitlines()
assert len(a_lines) == len(b_lines), f"line count mismatch: {len(a_lines)} vs {len(b_lines)}"
for idx, (la, lb) in enumerate(zip(a_lines, b_lines)):
    da = json.loads(la)
    db = json.loads(lb)
    da.pop("probe_ms", None)
    db.pop("probe_ms", None)
    assert da == db, f"diff at line {idx+1}: {da} vs {db}"
print(f"BASIS_MATCH {len(a_lines)} lines")
PY
