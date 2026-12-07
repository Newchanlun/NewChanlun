#!/bin/bash
set -euo pipefail
r=/Volumes/AgentStorage/fm/work/verify-2607-r1
p=$r-packages
b=703d9e2c18c6b604016e41f6fcc149f0f4abe38e
h=31444e8cde4f5d4ffff422545ee134df4a89469e
cd "$r"
test "$(git rev-parse HEAD)" = "$b"
test "$(realpath "$p")" = "$p"
test "$(realpath "$p/mathlib")" = "$p/mathlib"
d=/tmp/fm-pre-verify-2607-r1
test "$(findmnt -n -o FSTYPE -T "$d")" = tmpfs
cg="/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)"
printf 'memory.max=%s\n' "$(cat "$cg/memory.max")"
exec env -i HOME=/home/silencehan ELAN_HOME=/home/silencehan/.elan PATH=/usr/bin:/bin \
 flock /home/silencehan/.fm-review-2584.lock timeout -k 30s 90m \
 python3 -I "$r/formal_math/verification/runner/run.py" --repo "$r" \
 --base "$b" --head "$h" --branch decl/fm-w3-rhythm --workdir "$d/gate-$1" --packages "$p"
