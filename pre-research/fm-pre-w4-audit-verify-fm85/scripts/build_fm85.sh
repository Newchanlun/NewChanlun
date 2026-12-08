#!/usr/bin/env bash
set -euo pipefail
REPO="/var/tmp/fm-pre-w4-audit-verify-fm85/repo"
LOGDIR="/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-verify-fm85/logs"

cd "$REPO"
# shellcheck disable=SC1091
source "$REPO/scripts/fm_env.sh"

cd "$REPO/formal_math"
echo "packages realpath: $(realpath .lake/packages)"
echo "mathlib realpath: $(realpath .lake/packages/mathlib)"
which lean lake
lean --version
lake --version

lake build --wfail Chan.Audit.Cases.Fm85AuthorCases 2>&1 | tee "$LOGDIR/lake-build.log"
