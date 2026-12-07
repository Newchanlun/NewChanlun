#!/bin/bash
set -eu
p=/Volumes/AgentStorage/fm/tmp/verify-2600-r5-packages
r=/Volumes/AgentStorage/fm/work/verify-2600-r5
cd "$r"
test "$(git rev-parse HEAD)" = a4984f9c1204ea7bc6bc12c4c78be0175323e3f0
test "$(realpath "$p")" = "$p"
test "$(realpath "$p/mathlib")" = "$p/mathlib"
group=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
printf 'memory.max=%s\n' "$(cat "$group/memory.max")"
exec env -i HOME=/home/silencehan ELAN_HOME=/home/silencehan/.elan PATH=/usr/bin:/bin \
  flock /home/silencehan/.fm-review-2584.lock \
  timeout -k 30s 90m /usr/bin/python3 -I "$r/formal_math/verification/runner/run.py" \
  --repo "$r" --base a4984f9c1204ea7bc6bc12c4c78be0175323e3f0 --head c27f31d66244c15e1d5b1242970afff839edd47f \
  --branch proof/fm-w3-foundation-batch1 --workdir "/var/tmp/verify-2600-r5-ram/gate-$1" --packages "$p"

