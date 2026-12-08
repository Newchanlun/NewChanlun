set -eu
cd /var/tmp/fm-pre-w4-draft-fm40c
export FM_TMPDIR="$PWD/tmp"
source scripts/fm_env.sh
cd formal_math
gold=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
mkdir -p .lake
cp -a "$gold" .lake/packages
test "$(realpath .lake/packages)" = "$PWD/.lake/packages"
test "$(realpath .lake/packages/mathlib)" = "$PWD/.lake/packages/mathlib"
if find .lake/packages -type l -print -quit | grep -q .; then
  printf '%s\n' '依赖副本存在符号链接，先检查链接目标。'
  exit 1
fi
find .lake/packages \( -type d -o -type f \) ! -perm -u+w -exec chmod u+w {} +
lake --help | grep -E 'no-build|offline'
lake --no-build build Chan.Defs.Dynamics.ForceSpec Chan.Defs.Dynamics.Divergence Chan.Proofs.StructImpulseBasics
