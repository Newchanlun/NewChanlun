#!/bin/zsh
set -eu
setopt PIPE_FAIL
cd "${0:A:h}"
lean=${SECTOR_LEAN:-"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"}
if [[ -n ${SECTOR_DEPS:-} ]]; then
  deps=$SECTOR_DEPS
else
  gold=(/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0/*/.lake/build/lib/lean(N))
  if (( ${#gold} == 0 )); then print -u2 '请通过 SECTOR_DEPS 提供 Lean 4.36.0 同版 Mathlib 的绝对依赖路径串。'; exit 2; fi
  deps="${(j.:.)gold}"
fi
out=$(mktemp -d "${TMPDIR:-/tmp}/sector-migration.XXXXXXXX")
trap 'rm -rf "$out"' EXIT
mkdir "$out/SectorMigration"
export LEAN_PATH="$out:$deps"
"$lean" --version
for mod in Cell Range Event Build Cases; do
  print -- "从源码重编 SectorMigration.$mod"
  "$lean" -j1 -DautoImplicit=false -DwarningAsError=true -o "$out/SectorMigration/$mod.olean" "SectorMigration/$mod.lean"
done
print -- '五个模块从源码通过。'
