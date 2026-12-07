#!/bin/bash
set -eu
p=/Volumes/AgentStorage/fm/tmp/verify-2600-r6-packages
r=/Volumes/AgentStorage/fm/work/verify-2600-r6
cd "$r"
test "$(git rev-parse HEAD)" = cbad303db76b8496c8764e51ff1494ce2008c9f9
test "$(realpath "$p")" = "$p"
test "$(realpath "$p/mathlib")" = "$p/mathlib"
group=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
printf 'memory.max=%s\n' "$(cat "$group/memory.max")"
exec env -i HOME=/home/silencehan ELAN_HOME=/home/silencehan/.elan PATH=/usr/bin:/bin \
  flock /home/silencehan/.fm-review-2584.lock \
  timeout -k 30s 90m /usr/bin/python3 -I "$r/formal_math/verification/runner/run.py" \
  --repo "$r" --base cbad303db76b8496c8764e51ff1494ce2008c9f9 --head cd9e89935693e3babb67f89b83fc11cb8a7240bd \
  --branch proof/fm-w3-foundation-batch1 --workdir "/var/tmp/verify-2600-r6-ram/gate-$1" --packages "$p"

