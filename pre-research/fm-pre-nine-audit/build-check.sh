#!/bin/bash
set -e
cd "$(dirname "$0")"
A=$PWD
D=$(dirname "$A")
for t in nine regroup; do
  w=$A/build/$t; mkdir -p "$w"
  [ -d "$w/NEW4" ] || cp -cR "$D/fm-pre-$t/NEW4" "$w/"
  cd "$w/NEW4"
  for mode in plain wfail; do
    find .lake/build -type d -name ChanExplore -prune -exec rm -rf {} +
    find .lake/build -type f -name 'ChanExplore.*' -delete
    opts=(); if [ "$mode" = wfail ]; then opts+=(--wfail); fi
    lake build "${opts[@]}" > "$A/$t-$mode.log" 2>&1
    echo "$t-$mode: $(tail -1 "$A/$t-$mode.log")"
  done
  cd "$A"
done
