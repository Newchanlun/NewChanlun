#!/bin/bash
set -eu
gold=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
entry="$PWD/formal_math/.lake/packages"
mkdir -p "$entry"
mount -o bind,ro "$gold" "$entry"
findmnt -n -o SOURCE,OPTIONS -M "$entry"
test -d "$entry/mathlib"
