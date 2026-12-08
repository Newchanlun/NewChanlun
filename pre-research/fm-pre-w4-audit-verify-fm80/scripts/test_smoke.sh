#!/usr/bin/env bash
set -euo pipefail

REPO="/var/tmp/fm-pre-w4-audit-verify-fm80/repo"
cd "$REPO"
source scripts/fm_env.sh

cd "$REPO/formal_math"
echo "packages realpath: $(realpath .lake/packages)"
echo "mathlib realpath:  $(realpath .lake/packages/mathlib)"
which lean lake
lean --version
lake --version

lake build --wfail --offline Chan.Smoke
