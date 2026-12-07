#!/usr/bin/env bash
set -eu
entry="$PWD/build/formal_math/.lake/packages"
gold=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
mkdir -p "$entry"
test -z "$(ls -A "$entry")"
sudo -n mount -o bind,ro "$gold" "$entry"
findmnt -M "$entry" -o TARGET,VFS-OPTIONS,FSROOT
