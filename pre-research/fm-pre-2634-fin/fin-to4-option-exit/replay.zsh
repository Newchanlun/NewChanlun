#!/bin/zsh
set -eu
cd ${0:A:h}
export ELAN_TOOLCHAIN=$(cat lean-toolchain)
if [[ -z ${MATHLIB_SEARCH_PATH:-} ]]; then
  roots=(/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0/*/.lake/build/lib/lean(N))
  (( ${#roots} )) || { echo '请设置 MATHLIB_SEARCH_PATH 为锁版 mathlib 与依赖的已编译库路径' >&2; exit 1; }
  MATHLIB_SEARCH_PATH=${(j.:.)roots}
fi
export LEAN_PATH="$PWD/build:$MATHLIB_SEARCH_PATH"
L=${LEAN_BIN:-lean}
"$L" --version | grep -F 'version 4.36.0' >&2
mods=(ChanLab/Proved/Signal/AmericanCRR ChanLab/Proved/Fin/FundFills ChanLab/Proved/Fin/Portfolio/JointLoss ChanLab/Proved/Fin/Expiry/Renewal ChanLab/Proved/Fin/Prefix/Execution)
case ${1:-all} in
 baseline) ;;
 all) mods+=(TO4/Comparison TO4/Paths TO4/TwoLoss Consumer);;
 read) exec "$L" -j1 -DwarningAsError=true -R . --run Read.lean;;
 *) mods=("$@");;
esac
for f in "${mods[@]}"; do
  mkdir -p "build/${f:h}"
  echo "编译 $f"
  "$L" -j1 -DwarningAsError=true -DautoImplicit=false -R . -o "build/$f.olean" "$f.lean"
done
