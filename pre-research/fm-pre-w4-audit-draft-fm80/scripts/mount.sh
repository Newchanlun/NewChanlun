#!/usr/bin/env bash
set -euo pipefail
work=/var/tmp/fm-pre-w4-audit-draft-fm80
cd "$work/repo/formal_math"
gold=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
mkdir -p .lake
if [ -e .lake/packages ]; then
  printf '挂载前要求不存在 .lake/packages；请先只在任务目录归置旧副本\n' >&2
  exit 2
fi
mkdir .lake/packages
sudo -n mount -o bind,ro "$gold" .lake/packages
findmnt -T "$PWD/.lake/packages" -no TARGET,SOURCE,FSTYPE,OPTIONS
findmnt -T "$PWD/.lake/packages/mathlib" -no OPTIONS | grep -Eq '(^|,)ro(,|$)'
test -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Algebra/BigOperators/Fin.olean
