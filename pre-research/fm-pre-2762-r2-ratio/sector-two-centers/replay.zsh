#!/bin/zsh
set -euo pipefail
cd "${0:A:h}"
deps=${PACKAGES_DIR:-/Volumes/AgentStorage/fm-2753-r2/review-fin-call-replication-port.MFgFAS/src/formal_math/.lake/packages}
lean=${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean}
ext=("$deps"/*/.lake/build/lib/lean(N))
(( ${#ext} )) || { print -u2 '需 Lean 4.36.0 对应的已编译外部依赖 PACKAGES_DIR'; exit 1; }
out=${BUILD_OUT:-${PWD}/work/build}
[[ "$out" = /* ]] || out="$PWD/$out"
mkdir -p "$out"
export LEAN_PATH="$out:${(j.:.)ext}"
"$lean" --version
while read -r mod; do
  p=${mod//./\/}
  mkdir -p "${out}/${p:h}"
  print -- "$mod"
  (cd source && "$lean" -j1 -DwarningAsError=true -o "${out}/${p}.olean" "${p}.lean")
done < source-order
(cd source && "$lean" -j1 -M7500 -DwarningAsError=true -o "$out/TwoCenters.olean" TwoCenters.lean)
(cd source && "$lean" -j1 -DwarningAsError=true Read.lean)
(cd source && "$lean" -j1 -DwarningAsError=true --run Prices.lean > "$out/raw-prices.tsv")
print -- "逐拍报价：$out/raw-prices.tsv"
