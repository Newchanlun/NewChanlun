#!/usr/bin/env bash
set -euo pipefail

REPO=/var/tmp/fm-pre-w4-cex-fm23/repo
OUT=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm23
export FM_TMPDIR=/var/tmp/fm-pre-w4-cex-fm23/tmp
mkdir -p "$FM_TMPDIR"

source "$REPO/scripts/fm_env.sh"
cd "$REPO/formal_math"

echo "=== 1. 运行 lean_cex_verify.lean ==="
lake env lean "$OUT/scripts/lean_cex_verify.lean" 2>&1 | tee "$OUT/logs/lean_cex_verify.log"

echo "=== 2. 复核探针工具链可用性（aesop/grind/rfl 在 nocap_depthShiftRank 上的原始输出） ==="
for tac in rfl decide simp omega grind aesop; do
  python3 - "$tac" << 'PY'
import sys
from pathlib import Path
tac = sys.argv[1]
p = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm23/inputs/Fm23Stmts.lean")
txt = p.read_text()
# replace only nocap_depthShiftRank's sorry
marker = "theorem nocap_depthShiftRank (k : Nat) :\n    DepthShiftRank noCapRule noCapRule k := by\n  sorry"
assert marker in txt
new_txt = txt.replace(marker, f"theorem nocap_depthShiftRank (k : Nat) :\n    DepthShiftRank noCapRule noCapRule k := by\n  {tac}", 1)
Path(f"/var/tmp/fm-pre-w4-cex-fm23/work/check_probe_{tac}.lean").write_text(new_txt)
PY
  echo "--- tactic: $tac ---"
  lake env lean "/var/tmp/fm-pre-w4-cex-fm23/work/check_probe_${tac}.lean" 2>&1 | grep -A 3 "error:" || true
done
