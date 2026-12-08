set -eo pipefail
root=/var/tmp/fm-pre-w4-rev-fm21
cd "$root/repo"
export FM_TMPDIR="$root/tmp"
source scripts/fm_env.sh
cd formal_math
mkdir .lake
cp -a /Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0 .lake/packages
test "$(realpath .lake/packages/mathlib)" = "$PWD/.lake/packages/mathlib"
find .lake/packages \( -type d -o -type f \) -exec chmod u+w {} +
lake build Chan.Proofs.CanonicalTowerHistory Chan.Proofs.CutChainBasics Chan.Proofs.DirectionReadersStructure Chan.Proofs.InterfaceLaws Chan.Proofs.CanonicalTowerExistence |& awk '{print; fflush(); if ($0 ~ /Built Mathlib|Building Mathlib/) exit 31}'
