set -eo pipefail
d=/var/tmp/fm-pre-w4-cex-fm21
cd "$d/repo/formal_math"
mkdir -p .lake
cp -a /Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0 .lake/packages
p="$PWD/.lake/packages"
test "$(realpath "$p")" = "$p"
test "$(realpath "$p/mathlib")" = "$p/mathlib"
if find "$p" -type l -lname '/*' -print -quit | grep -q .; then exit 7; fi
export FM_TMPDIR="$d/tmp"
source ../scripts/fm_env.sh
lake build Chan.Proofs.CanonicalTowerHistory Chan.Proofs.CutChainBasics Chan.Proofs.CleanSplitBase Chan.Proofs.InterfaceLaws Chan.Proofs.DirectionReadersStructure Chan.Proofs.RealEndpoints
