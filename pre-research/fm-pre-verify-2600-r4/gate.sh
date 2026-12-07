#!/bin/bash
set -eu
p=/Volumes/AgentStorage/fm/tmp/verify-2600-r4-packages
r=/Volumes/AgentStorage/fm/work/verify-2600-r4
cd "$r"
test "$(git rev-parse HEAD)" = 8773b265ef978d80e515e435d837102298d12fb2
test "$(realpath "$p")" = "$p"
test "$(realpath "$p/mathlib")" = "$p/mathlib"
group=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
printf 'memory.max=%s\n' "$(cat "$group/memory.max")"
exec env -i HOME=/home/silencehan ELAN_HOME=/home/silencehan/.elan PATH=/usr/bin:/bin \
  flock /home/silencehan/.fm-review-2584.lock \
  timeout -k 30s 90m /usr/bin/python3 -I "$r/formal_math/verification/runner/run.py" \
  --repo "$r" --base 8773b265ef978d80e515e435d837102298d12fb2 --head e49ce6e2661bc19826a86d0582d3fe601c009b1c \
  --branch proof/fm-w3-foundation-batch1 --workdir "/var/tmp/verify-2600-r4-ram/gate-$1" --packages "$p"

