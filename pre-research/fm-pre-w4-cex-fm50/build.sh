#!/usr/bin/env bash
# 在 OrbStack 内运行：只读绑定金源，只编用得到的模块
set -euo pipefail
task=/var/tmp/fm-pre-w4-cex-fm50
gold=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
cd "$task/repo/formal_math"
export FM_TMPDIR="$task/tmp"
source ../scripts/fm_env.sh
mkdir -p .lake/packages
entry="$PWD/.lake/packages"
if ! mountpoint -q "$entry"; then
  sudo mount --bind "$gold" "$entry"
  sudo mount -o remount,ro,bind "$entry"
fi
findmnt -no OPTIONS "$entry" | tr ',' '\n' | grep -qx ro
echo "packages 挂载为只读：$(findmnt -no SOURCE,OPTIONS "$entry")"
test -f "$entry/mathlib/.lake/build/lib/lean/Mathlib/Tactic/Linarith.olean"
lake build --old \
  +Chan.Defs.Limits.Liveness \
  +Chan.Defs.Alt.Zigzag \
  +Chan.Proofs.DivergenceLimitsBoundedTerm \
  +Chan.Proofs.DivergenceCloseout \
  +Chan.Proofs.HistoryBasics \
  +Chan.Proofs.CanonicalTowerBase \
  +Chan.Proofs.CanonicalTowerExistence \
  +Chan.Proofs.CutChainBasics \
  +Chan.Audit.Math.Fm84B37 \
  +Chan.Audit.Math.Fm84EmptyTower
