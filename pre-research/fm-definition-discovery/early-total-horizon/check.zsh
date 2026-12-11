#!/bin/zsh
set -euo pipefail
cd "${0:A:h}"
: ${REPO:?REPO=含冻结提交的 NewChanlun 检出}
: ${CACHE:=/Volumes/AgentStorage/fm-2753-r2/review-fin-call-replication-port.MFgFAS/src}
: ${PACKAGES:=$CACHE/formal_math/.lake/packages}
: ${LEAN_BIN:=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean}
tmp=$(mktemp -d "$PWD/.build.XXXXXX"); trap 'rm -rf "$tmp"' EXIT
ps=("$tmp" "$CACHE"/formal_{lab,math}/.lake/build/lib/lean "$PACKAGES"/*/.lake/build/lib/lean(N)); export LEAN_PATH="${(j.:.)ps}"
for f in Quotient Cross; do
 git -C "$REPO" show "e234b69b0353c773f4e8d858a847c89c0c4e0e46:pre-research/fm-definition-discovery/time-level-early-break/frozen/$f.lean" > "$tmp/$f.lean"
 "$LEAN_BIN" -j1 -DwarningAsError=true -R "$tmp" -o "$tmp/$f.olean" "$tmp/$f.lean" > "$tmp/$f.log" || { cat "$tmp/$f.log"; exit 1; }
done
"$LEAN_BIN" --version
"$LEAN_BIN" -j1 -DwarningAsError=true Horizon.lean
