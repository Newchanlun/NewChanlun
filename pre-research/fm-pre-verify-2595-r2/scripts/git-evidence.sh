#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/../checkout"
B=ee083f94e12b6bcba2e8b906810f1495d1c0f33d
O=e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4
A=479b57481a69ea784588d961b18328f45a7d0bcf
F=1769b75b1d042ac740fbb2719f171053a1a0b338
git log -1 --format='%H %P %T'
git merge-tree --write-tree "$F" "$B"
git rev-parse "$F:formal_math" HEAD:formal_math
git rev-list --count "$O..$B"
git diff --name-only "$O" "$B"
git diff --numstat "$A" "$F"
git diff --numstat "$B" HEAD
git diff "$B" HEAD | git patch-id --stable
