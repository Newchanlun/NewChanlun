#!/bin/zsh
set -eu
cd ${0:A:h}
roots=(/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0/*/.lake/build/lib/lean(N))
lean=${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean}
out=${BUILD_DIR:-"$PWD/build"}; mkdir -p "$out"; out=${out:A}
export LEAN_PATH="$out:${MATHLIB_SEARCH_PATH:-${(j.:.)roots}}"
"$lean" --version
compile() {
 local f=$1
 echo "编译 $f"
 mkdir -p "$out/${f:h}"
 "$lean" -j1 -DwarningAsError=true -R . "$f" -o "$out/${f:r}.olean"
}
cd src
if [[ "$#" -gt 0 && "$1" != upstream ]]; then for f in "$@"; do compile "$f"; done; exit; fi
while IFS= read -r f; do compile "$f"; done < ../upstream.list
if [[ "$#" = 0 ]]; then for f in Dynamic/Execution.lean Dynamic/Policy.lean Dynamic/History.lean Dynamic/Example.lean Dynamic/Ledger.lean; do compile "$f"; done; fi
