#!/usr/bin/env bash
set -euo pipefail

WS="/var/tmp/fm-pre-w4-rev-fm25"
GOLD="/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0"
COMMIT="8852fec33e6a2750b45f803e6a93bb354efb75fe"

if [ -e "$WS" ]; then
  echo "Workspace $WS already exists, aborting." >&2
  exit 1
fi

git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git "$WS"
git -C "$WS" sparse-checkout set formal_math scripts
git -C "$WS" checkout "$COMMIT"
git -C "$WS" rev-parse HEAD

mkdir -p "$WS/formal_math/.lake/packages"
sudo mount --bind "$GOLD" "$WS/formal_math/.lake/packages"
sudo mount -o remount,ro,bind "$WS/formal_math/.lake/packages"
findmnt "$WS/formal_math/.lake/packages"
ls -la "$WS/formal_math/.lake/packages" | head -n 20
