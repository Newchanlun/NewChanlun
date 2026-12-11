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
if (( $# > 0 )); then cd src; for f in "$@"; do compile "$f"; done; exit; fi
cd src
while IFS= read -r f; do compile "$f"; done < ../upstream.list
for f in Named/Market.lean Named/Execution.lean Named/Capacity.lean Consumer.lean; do compile "$f"; done
