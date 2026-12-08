#!/usr/bin/env bash
set -euo pipefail

REPO=/var/tmp/fm-pre-w4-cex-fm23/repo
export FM_TMPDIR=/var/tmp/fm-pre-w4-cex-fm23/tmp
mkdir -p "$FM_TMPDIR"

source "$REPO/scripts/fm_env.sh"
cd "$REPO/formal_math"
lake build Chan.Proofs.LevelTowerBasics
