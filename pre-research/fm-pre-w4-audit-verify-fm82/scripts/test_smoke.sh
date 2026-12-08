#!/usr/bin/env bash
set -euo pipefail

cd /var/tmp/fm-pre-w4-audit-verify-fm82/repo
source scripts/fm_env.sh
cd formal_math

echo "=== realpath check ==="
realpath .lake/packages
realpath .lake/packages/mathlib

echo "=== dry smoke build ==="
lake build --wfail Chan.Smoke
