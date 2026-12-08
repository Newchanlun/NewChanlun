set -eo pipefail
d=/var/tmp/fm-pre-w4-cex-fm21
cd "$d/repo/formal_math"
export FM_TMPDIR="$d/tmp"
source ../scripts/fm_env.sh
lake build ChanTest.Fm2556NestedAndLimitsWitnesses
