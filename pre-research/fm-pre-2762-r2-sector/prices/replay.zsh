#!/bin/zsh
set -eu
setopt PIPE_FAIL
here=${0:A:h}
lean=${SECTOR_LEAN:-"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"}
if [[ -n ${SECTOR_DEPS:-} ]]; then deps=$SECTOR_DEPS; else
  gold=(/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0/*/.lake/build/lib/lean(N))
  if (( ${#gold} == 0 )); then print -u2 '请用 SECTOR_DEPS 指定同版 Mathlib 的绝对搜索路径串。'; exit 2; fi
  deps="${(j.:.)gold}"
fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/sector-prices.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/obj/SectorPrices" "$tmp/obj/SectorMigration"
tar -xzf "$here/upstream/sector-migration-proof.tar.gz" -C "$tmp" SectorMigration
export LEAN_PATH="$tmp/obj:$deps"
"$lean" --version
cd "$tmp"
for f in Cell Range Event Build; do
  print -- "重编冻结父件的 SectorMigration.$f"
  "$lean" -j1 -DautoImplicit=false -DwarningAsError=true -o "$tmp/obj/SectorMigration/$f.olean" "SectorMigration/$f.lean"
done
cd "$here"
for f in Model TwoTicks Panel Controls; do
  print -- "重编 SectorPrices.$f"
  "$lean" -j1 -DautoImplicit=false -DwarningAsError=true -o "$tmp/obj/SectorPrices/$f.olean" "SectorPrices/$f.lean"
done
python3 "$here/recalc.py" "$tmp/pairs.csv"
cmp "$here/pairs.csv" "$tmp/pairs.csv"
print -- '四个新增模块通过；逐窗重算的45对价格、类别和真实上穿周期与冻结表相同。'
