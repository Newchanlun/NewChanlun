#!/usr/bin/env bash
set -euo pipefail

WS="/var/tmp/fm-pre-w4-l1-fm25"
BRANCH="proof/fm-w4-fm25"
HEAD_SHA="$(git -C "$WS" rev-parse HEAD)"
echo "LOCAL_HEAD=$HEAD_SHA"

pushed=0
for i in 1 2 3 4 5; do
  if git -C "$WS" push -u origin "$BRANCH"; then
    pushed=1
    break
  fi
  echo "Push retry $i..." >&2
  sleep 2
done
if [ "$pushed" -ne 1 ]; then
  echo "PUSH FAILED" >&2
  exit 1
fi

for i in 1 2 3 4 5; do
  REMOTE_SHA="$(git -C "$WS" ls-remote --heads origin "$BRANCH" | awk '{print $1}')"
  if [ -n "$REMOTE_SHA" ]; then
    break
  fi
  sleep 2
done
echo "REMOTE_HEAD=$REMOTE_SHA"
test "$HEAD_SHA" = "$REMOTE_SHA"

if findmnt -R "$WS" >/dev/null 2>&1; then
  echo "ERROR: mountpoint still active under $WS" >&2
  exit 1
fi

if [ -d "$WS/formal_math/.lake/packages" ]; then
  chmod -R u+w "$WS/formal_math/.lake/packages"
fi
rm -rf "$WS"
test ! -e "$WS"
echo "CLEANUP_OK"
df -h
