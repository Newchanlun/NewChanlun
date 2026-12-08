#!/usr/bin/env bash
set -Eeuo pipefail
cd /var/tmp/fm-pre-2633-lab-probe
for tag in jia yi-formal-first yi yi-final yi-formal-return yi-build-with-manifest bing-formal-first bing bing-formal-return; do
  if [[ -e logs/$tag.log ]]; then
    echo "== $tag =="
    tail -n 9 "logs/$tag.log"
    echo -n "total compiler invocations: "
    wc -l < "logs/$tag.lean.log"
    echo -n "Chan compiler invocations: "
    grep -c '/formal_math/Chan/' "logs/$tag.lean.log" || :
    if [[ -s logs/$tag.guard.log ]]; then cat "logs/$tag.guard.log"; fi
    if [[ -f measure/$tag.diff.log ]]; then head -n 7 "measure/$tag.diff.log"; fi
  fi
done
