#!/bin/bash
set -eu
out=$1
shift
for n in 1 2 3 4 5; do
 if gh "$@" > "$out.tmp"; then mv "$out.tmp" "$out"; exit 0; fi
 sleep "$n"
done
exit 1
