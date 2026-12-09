#!/usr/bin/env bash
set -euo pipefail

WS="/var/tmp/fm-pre-w4-l1-fm25"
GOLD="/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0"
COMMIT="8852fec33e6a2750b45f803e6a93bb354efb75fe"
BRANCH="proof/fm-w4-fm25"

if [ ! -d "$WS/.git" ]; then
  rm -rf "$WS"
  for i in 1 2 3 4 5; do
    if git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git "$WS"; then
      break
    fi
    rm -rf "$WS"
    sleep 2
  done
fi

git -C "$WS" sparse-checkout set formal_math scripts
for i in 1 2 3 4 5; do
  if git -C "$WS" checkout -B "$BRANCH" "$COMMIT"; then
    break
  fi
  sleep 2
done
git -C "$WS" rev-parse HEAD

if [ ! -d "$WS/formal_math/.lake/packages/mathlib" ]; then
  mkdir -p "$WS/formal_math/.lake"
  cp -a "$GOLD" "$WS/formal_math/.lake/packages"
fi

entry="$WS/formal_math/.lake/packages"
test -d "$entry/mathlib"
test "$(realpath "$entry")" = "$entry"
test "$(realpath "$entry/mathlib")" = "$entry/mathlib"
echo "SETUP_OK: $(git -C "$WS" rev-parse --abbrev-ref HEAD) @ $(git -C "$WS" rev-parse HEAD)"
