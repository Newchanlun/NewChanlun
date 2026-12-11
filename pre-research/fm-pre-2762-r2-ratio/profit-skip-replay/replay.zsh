#!/bin/zsh
set -eu
setopt PIPE_FAIL
here=${0:A:h}
cd "$here"
lean=${SKIP_LEAN:-"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"}
if [[ -n ${SKIP_DEPS:-} ]]; then deps=$SKIP_DEPS; else
  gold=(/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0/*/.lake/build/lib/lean(N))
  (( ${#gold} > 0 )) || { print -u2 '请设置 SKIP_DEPS（同版 mathlib 搜索路径）。'; exit 2; }
  deps="${(j.:.)gold}"
fi
if [[ $# -eq 0 ]]; then
  tmp=$(mktemp -d "${TMPDIR:-/tmp}/profit-skip-replay.XXXXXXXX")
  trap 'rm -rf "$tmp"' EXIT
  build="$tmp"; files=(Machine Reserve Average Bridge Uniform Examples)
else
  build="$here/.obj"; files=("$@")
fi
mkdir -p "$build/SkipReplay"
export LEAN_PATH="$build:$deps"
"$lean" --version
for f in "${files[@]}"; do
  print -- "源码重编：SkipReplay.$f"
  "$lean" -j1 -DautoImplicit=false -DwarningAsError=true -o "$build/SkipReplay/$f.olean" "SkipReplay/$f.lean"
done
