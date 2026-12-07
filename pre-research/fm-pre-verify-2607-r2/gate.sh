#!/bin/bash
set -euo pipefail
r=/Volumes/AgentStorage/fm/work/verify-2607-r2
p=$r-packages
b=dacdab9ead1f96e4abd55bf39a8cc9207fd17d37
h=755fbafe43e82031caa164f4163eb4f317a0e4e2
cd "$r"
test "$(git rev-parse HEAD)" = "$b"
test "$(realpath "$p")" = "$p"
test "$(realpath "$p/mathlib")" = "$p/mathlib"
d=/tmp/fm-pre-verify-2607-r2
test "$(findmnt -n -o FSTYPE -T "$d")" = tmpfs
cg="/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)"
printf 'memory.max=%s\n' "$(cat "$cg/memory.max")"
exec env -i HOME=/home/silencehan ELAN_HOME=/home/silencehan/.elan PATH=/usr/bin:/bin \
 flock /home/silencehan/.fm-review-2584.lock timeout -k 30s 90m \
 python3 -I "$r/formal_math/verification/runner/run.py" --repo "$r" \
 --base "$b" --head "$h" --branch decl/fm-w3-rhythm --workdir "$d/gate-$1" --packages "$p"
