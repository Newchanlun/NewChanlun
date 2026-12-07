#!/usr/bin/env bash
set -euo pipefail
ROOT="/Volumes/AgentStorage/fm/work/fm-pre-2570-rework"
REPO="$ROOT/checkout"
BASE="92813154b5a82427a9604cb2ee24a1e4dbe33925"
HEAD="027f207bdb0f78ee78cba0904287a7d8a34bcb46"

git -C "$REPO" archive "$BASE" formal_math >/dev/null
git -C "$REPO" rev-parse "$BASE:formal_math/verification/runner/run.py" > "$ROOT/logs/run_py_blob.txt"

set +e
orb python3 -I "$REPO/formal_math/verification/runner/run.py" \
  --repo "$REPO" \
  --base "$BASE" \
  --head "$HEAD" \
  --branch proof/2570-direction-readers \
  --packages "$ROOT/packages" \
  --workdir /tmp/fm-pre-2570-rework-gate \
  > "$ROOT/logs/gate.log" 2>&1
RC=$?
echo "$RC" > "$ROOT/logs/gate_exit.txt"
exit "$RC"
