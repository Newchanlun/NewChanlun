#!/bin/bash
set -euo pipefail
r=/Volumes/AgentStorage/fm/work/verify-2607-r3
p=$r-packages
b=a12c0e897f0361073503f9b34d051be8c5631173
h=42fba2571d54e66ead584f25156190d3bea9fcdc
cd "$r"
test "$(git rev-parse HEAD)" = "$b"
test "$(realpath "$p")" = "$p"
test "$(realpath "$p/mathlib")" = "$p/mathlib"
d=/tmp/fm-pre-verify-2607-r3
test "$(findmnt -n -o FSTYPE -T "$d")" = tmpfs
cg="/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)"
printf 'memory.max=%s\n' "$(cat "$cg/memory.max")"
exec env -i HOME=/home/silencehan ELAN_HOME=/home/silencehan/.elan PATH=/usr/bin:/bin \
 flock /home/silencehan/.fm-review-2584.lock timeout -k 30s 90m \
 python3 -I "$r/formal_math/verification/runner/run.py" --repo "$r" \
 --base "$b" --head "$h" --branch decl/fm-w3-rhythm --workdir "$d/gate-$1" --packages "$p"
