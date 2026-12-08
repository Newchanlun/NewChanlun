set -eo pipefail
root=/var/tmp/fm-pre-w4-rev-fm21
cd "$root/repo"
export FM_TMPDIR="$root/tmp"
source scripts/fm_env.sh
cd formal_math
lake build Chan.Proofs.CleanSplitBase |& awk '{print; fflush(); if ($0 ~ /Built Mathlib|Building Mathlib/) exit 31}'
