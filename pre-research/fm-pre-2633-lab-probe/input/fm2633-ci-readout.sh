#!/usr/bin/env bash
set -Eeuo pipefail
root=/var/tmp/fm-pre-2633-lab-probe
base=37cb70ab3d02c490e6c244e5d694de530c5bad6b
cd "$root/repo"
out="$root/logs/ci-classifier.log"
head -n 2 "$out" > "$root/ci-prev.log"
cat "$root/ci-prev.log" > "$out"
python3 -I "$root/input/ci-classifier.py" "$PWD" "$base" c5ba91ad878ac5cda585c795138bf5ec5e88dc1d >> "$out"
ls -ld "$root/variants/jia/formal_lab/.lake/packages/mathlib"
