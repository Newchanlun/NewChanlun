#!/bin/bash
set -e
cd "$(dirname "$0")"
for mode in default wfail; do
 for d in NEW4/.lake/build/{ir,lib/lean}/{ChanExplore,ChanTest}; do rm -rf "$d"; done
 rm -f NEW4/.lake/build/{ir,lib/lean}/ChanExplore.*
 opts=()
 if [ "$mode" = wfail ]; then opts+=(--wfail); fi
 ./run lake build "${opts[@]}" --no-ansi >"logs/build-$mode.log" 2>&1
 echo "$mode exit=0" >> logs/build-status
done
