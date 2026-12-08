#!/usr/bin/env bash
set -euo pipefail
task=/var/tmp/fm-pre-w4-cex-fm40c
gold=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
cd "$task/repo/formal_math"
export FM_TMPDIR="$task/tmp"
source ../scripts/fm_env.sh
mkdir -p .lake
cp -a "$gold" .lake/packages
entry="$PWD/.lake/packages"
test "$(realpath "$entry")" = "$entry"
test "$(realpath "$entry/mathlib")" = "$entry/mathlib"
python3 - "$entry" <<'PY'
import pathlib, sys
p=pathlib.Path(sys.argv[1])
assert all(x.resolve().is_relative_to(p) for x in p.rglob('*') if x.is_symlink())
PY
find "$entry" \( -type f -o -type d \) -exec chmod u+w {} +
lake build --no-build +Mathlib.Tactic.Linarith || {
  test -f "$entry/mathlib/.lake/build/lib/lean/Mathlib/Tactic/Linarith.olean" || exit 1
  echo '外部目标无构建检查未命中，见上；改用仅项目模块构建、禁止依赖重新计算的模式'
}
lake build --old +Chan.Defs.Dynamics.Divergence +Chan.Proofs.StructImpulseBasics +Chan.Proofs.InterfaceLaws +ChanTest.StructImpulseWitnesses
