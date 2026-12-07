#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
DST="$PWD/formal_math/.lake/packages"
bash mount.sh
trap 'sudo umount "$DST"' EXIT
bash lean.sh python3 deps.py
out=formal_math/.lake/build/lib/lean
for m in TimelineF TimelineN; do bash lean.sh lean "$m.lean"; done
for m in Comparison RhythmWitnesses Fixtures Properties; do
  bash lean.sh lean -o "$out/$m.olean" "$m.lean"
done
for m in Causal Witnesses Finite MoreFinite; do bash lean.sh lean "$m.lean"; done
