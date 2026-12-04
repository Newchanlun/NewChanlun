#!/bin/bash
set -eu
cd "$(dirname "$0")/NEW4"
for mode in default wfail; do
  find .lake/build/lib/lean .lake/build/ir \( -path '*/ChanExplore/*' -o -name 'ChanExplore.*' \) -type f -delete
  if [ "$mode" = default ]; then lake build > "../BUILD.$mode.log" 2>&1; else lake build --wfail > "../BUILD.$mode.log" 2>&1; fi
  echo "$mode exit=$?"; tail -1 "../BUILD.$mode.log"
done
