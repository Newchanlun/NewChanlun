#!/usr/bin/env bash
set -euo pipefail
cd /var/tmp/fm-pre-w4-draft-fm21/formal_math
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
test -x "$(command -v lean)"
mkdir -p .lake
test "$(realpath .lake/packages/mathlib)" = "$PWD/.lake/packages/mathlib"
lean --version
lake build +Chan.Proofs.CanonicalTowerHistory +Chan.Proofs.CutChainBasics +Chan.Audit.Separation.Fm84TiedCuts |& awk '/Building (Mathlib\.|Mathlib:)/ {print; fflush(); exit 77} {print; fflush()}'
