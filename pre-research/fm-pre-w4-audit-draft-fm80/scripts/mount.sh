#!/usr/bin/env bash
set -euo pipefail
work=/var/tmp/fm-pre-w4-audit-draft-fm80
cd "$work/repo/formal_math"
gold=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
mv .lake/packages "$work/copy-interrupted"
mkdir .lake/packages
sudo -n mount -o bind,ro "$gold" .lake/packages
findmnt -T "$PWD/.lake/packages" -no TARGET,SOURCE,FSTYPE,OPTIONS
findmnt -T "$PWD/.lake/packages/mathlib" -no OPTIONS | grep -Eq '(^|,)ro(,|$)'
test -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Algebra/BigOperators/Fin.olean
