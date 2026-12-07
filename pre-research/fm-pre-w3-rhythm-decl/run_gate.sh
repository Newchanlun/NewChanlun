#!/usr/bin/env bash
set -euo pipefail

# Run 7-step formal_math gate inside OrbStack serially (never parallel with another gate).
REPO="$1"
BASE="$2"
HEAD="$3"
BRANCH="$4"
PACKAGES="$5"
WORKDIR="$6"
LOGFILE="$7"
KEEP_WORKDIR="${8:-0}"

# Wait for any other run.py or fm_audit to finish first.
while pgrep -f '[v]erification/runner/run\.py|[f]m_audit' >/dev/null 2>&1; do
  sleep 5
done

chmod -R u+w "$WORKDIR" 2>/dev/null || true
rm -rf "$WORKDIR"

cleanup() {
  if [ "$KEEP_WORKDIR" != "1" ]; then
    chmod -R u+w "$WORKDIR" 2>/dev/null || true
    rm -rf "$WORKDIR"
  fi
}
trap cleanup EXIT

cd "$REPO"
rc=0
env -i HOME=/home/silencehan ELAN_HOME=/home/silencehan/.elan PATH=/usr/bin:/bin \
  /usr/bin/flock /home/silencehan/.fm-gate-serial.lock \
  /usr/bin/python3 -I "$REPO/formal_math/verification/runner/run.py" \
    --repo "$REPO" \
    --base "$BASE" \
    --head "$HEAD" \
    --branch "$BRANCH" \
    --workdir "$WORKDIR" \
    --packages "$PACKAGES" >"$LOGFILE" 2>&1 || rc=$?

cat "$LOGFILE"
exit "$rc"
