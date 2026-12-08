#!/usr/bin/env bash
set -euo pipefail
task=/var/tmp/fm-pre-w4-cex-fm40c
ref=5df598e3c815a1cc1677298fd905b97aea71053b
tmp=$(mktemp -d /var/tmp/fm40c-input.XXXXXXXX)
trap 'rm -f "$tmp/Fm40cStmts.lean" "$tmp/Fm40cWitnesses.lean"; rmdir "$tmp"' EXIT
cd "$tmp"
for name in Fm40cStmts Fm40cWitnesses; do
  gh api "repos/Newchanlun/NewChanlun/contents/pack/w4-stmts/draft/$name.lean?ref=$ref" \
    -H "Accept: application/vnd.github.raw" > "$name.lean"
done
printf '%s\n' \
  '562394736aaed07e5e3271a712fd1c0e87c6cbedbde5384c2a12a44b10a1eff2  Fm40cStmts.lean' \
  'f746672d9dac0e33089a86041320331ad9d0cc642a79373db8dc6eb31f612d76  Fm40cWitnesses.lean' |
  shasum -a 256 -c
orb cp "$tmp"/Fm40c{Stmts,Witnesses}.lean "$task/"
