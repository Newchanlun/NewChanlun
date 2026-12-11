#!/bin/zsh
set -eu
cd "${0:A:h}"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/x46-signal-exit.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
export X46_OBJ="$tmp"
zsh use.zsh --version
for src in Reader Prices Stream Account Competition; do
  print -- "重编 X46.$src"
  zsh use.zsh -o "$tmp/X46/$src.olean" "X46/$src.lean"
done
zsh use.zsh --run Verify.lean
