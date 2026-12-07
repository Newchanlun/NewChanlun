#!/usr/bin/env bash
set -euo pipefail

# Run 7-step formal_math gate inside OrbStack serially from independent trusted baseline checkout.
TRUSTED_BASE="$1"
REPO="$2"
BASE="$3"
HEAD="$4"
BRANCH="$5"
PACKAGES="$6"
WORKDIR="$7"
LOGFILE="$8"
KEEP_WORKDIR="${9:-0}"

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

cd "$TRUSTED_BASE"
rc=0
env -i HOME=/home/silencehan ELAN_HOME=/home/silencehan/.elan PATH=/usr/bin:/bin \
  /usr/bin/flock /home/silencehan/.fm-gate-serial.lock \
  /usr/bin/python3 -I "$TRUSTED_BASE/formal_math/verification/runner/run.py" \
    --repo "$REPO" \
    --base "$BASE" \
    --head "$HEAD" \
    --branch "$BRANCH" \
    --workdir "$WORKDIR" \
    --packages "$PACKAGES" >"$LOGFILE" 2>&1 || rc=$?

cat "$LOGFILE"
exit "$rc"
