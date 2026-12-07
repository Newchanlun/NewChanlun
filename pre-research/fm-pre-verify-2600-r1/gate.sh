#!/bin/bash
set -eu
p=/Volumes/AgentStorage/fm/tmp/verify-2600-r1-packages
r=/Volumes/AgentStorage/fm/work/verify-2600-r1
cd "$r"
test "$(git rev-parse HEAD)" = cf482eae3b411769f6e7de4813453fdbf59e94ec
test "$(realpath "$p")" = "$p"
test "$(realpath "$p/mathlib")" = "$p/mathlib"
group=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
printf 'memory.max=%s\n' "$(cat "$group/memory.max")"
exec env -i HOME=/home/silencehan ELAN_HOME=/home/silencehan/.elan PATH=/usr/bin:/bin \
  flock /home/silencehan/.fm-review-2584.lock \
  timeout -k 30s 90m /usr/bin/python3 -I "$r/formal_math/verification/runner/run.py" \
  --repo "$r" --base cf482eae3b411769f6e7de4813453fdbf59e94ec --head 916353180ee9fe04fc55eadd01e1ed82776edb21 \
  --branch proof/fm-w3-foundation-batch1 --workdir "/var/tmp/verify-2600-r1-ram/gate-$1" --packages "$p"

