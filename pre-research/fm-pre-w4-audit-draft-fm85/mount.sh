#!/bin/bash
set -euo pipefail
t=/var/tmp/fm-pre-w4-audit-draft-fm85
cd "$t/baseline/formal_math"
chmod u+w .lake/packages
mv .lake/packages "$t/copy-interrupted"
mkdir .lake/packages
sudo -n mount -o bind,ro /Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0 .lake/packages
findmnt -T "$PWD/.lake/packages" -no TARGET,SOURCE,FSTYPE,OPTIONS
findmnt -T "$PWD/.lake/packages/mathlib" -no OPTIONS | grep -Eq '(^|,)ro(,|$)'
test -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Algebra/BigOperators/Fin.olean
