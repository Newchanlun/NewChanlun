#!/usr/bin/env bash
set -Eeuo pipefail
root=/var/tmp/fm-pre-2633-lab-probe
cd "$root"
test -d seed/mathlib/.lake/build/lib/lean
test ! -e repo/formal_lab
test -d repo/formal_math/.lake/packages
rm -rf -- "$root/repo/formal_math/.lake"
df -h .
exec bash input/build-entry.sh
