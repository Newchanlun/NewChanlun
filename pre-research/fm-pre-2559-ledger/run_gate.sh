#!/usr/bin/env bash
set -euo pipefail
D=/Volumes/AgentStorage/fm/tmp/fm-pre-2559-ledger
REPO="$D/repo"
BASE="$(git -C "$REPO" rev-parse main)"
HEAD="$(git -C "$REPO" rev-parse HEAD)"
BRANCH="$(git -C "$REPO" rev-parse --abbrev-ref HEAD)"
RUNNER="$D/runner_baseline.py"
git -C "$REPO" show "${BASE}:formal_math/verification/runner/run.py" > "$RUNNER"

W="$(mktemp -d /tmp/fm2559.XXXXXX)"
cleanup() {
  chmod -R u+w "$W" 2>/dev/null || true
  rm -rf "$W"
  rm -f "$RUNNER"
}
trap cleanup EXIT

set +e
env -i HOME="$HOME" ELAN_HOME="$HOME/.elan" PATH=/usr/bin:/bin \
  /usr/bin/python3 -I "$RUNNER" \
    --repo "$REPO" \
    --base "$BASE" \
    --head "$HEAD" \
    --branch "$BRANCH" \
    --workdir "$W" \
    --packages /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages \
    > "$D/gate.log" 2>&1
rc=$?
set -e
printf '%s\n' "$rc" > "$D/gate-exit.txt"
cat "$D/gate.log"
exit "$rc"
