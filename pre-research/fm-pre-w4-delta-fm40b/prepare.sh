#!/usr/bin/env bash
set -euo pipefail
task=/var/tmp/fm-pre-w4-delta-fm40b
checkout="$task/repo"
gold=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
cd "$checkout/formal_math"
test "$(git rev-parse HEAD)" = 37cb70ab3d02c490e6c244e5d694de530c5bad6b
test ! -w "$gold"
test ! -w "$gold/mathlib"
mkdir .lake
cp -a "$gold" .lake/packages
test "$(realpath .lake/packages)" = "$PWD/.lake/packages"
test "$(realpath .lake/packages/mathlib)" = "$PWD/.lake/packages/mathlib"
python3 - <<'PY'
from pathlib import Path
root = Path('.lake/packages').resolve()
for p in root.rglob('*'):
    if p.is_symlink() and not p.resolve().is_relative_to(root):
        raise SystemExit(f'副本含外部链接：{p}')
PY
cp "$task/StructImpulseBasics.lean" Chan/Proofs/
cp "$task/StructImpulseWitnesses.lean" ChanTest/
printf '%s\n' '独占依赖副本及候选文件已就位'
