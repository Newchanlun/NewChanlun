#!/usr/bin/env bash
set -euo pipefail
source /var/tmp/fm-pre-w4-cex-fm50/repo/scripts/fm_env.sh
python3 /Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm50/scripts/run_unfolded_probes.py
echo "=== Kernel Proofs Check ==="
cp /Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm50/scripts/cex_kernel_proofs.lean /var/tmp/fm-pre-w4-cex-fm50/cex_kernel_proofs.lean
cd /var/tmp/fm-pre-w4-cex-fm50/repo/formal_math
lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D linter.unusedVariables=true /var/tmp/fm-pre-w4-cex-fm50/cex_kernel_proofs.lean 2>&1 | tee /Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm50/cex_kernel_proofs.log
