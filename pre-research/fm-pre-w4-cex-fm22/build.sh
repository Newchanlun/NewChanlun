#!/bin/bash
set -eo pipefail
d=/var/tmp/fm-pre-w4-cex-fm22
cd "$d/repo/formal_math"
mkdir -p "$d/tmp"
export FM_TMPDIR="$d/tmp"
source ../scripts/fm_env.sh
lake build "$@"
