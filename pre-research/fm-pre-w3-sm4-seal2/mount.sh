#!/bin/bash
set -eu
m="$PWD/formal_math/.lake/packages"
mkdir -p "$m"
mount --bind /Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0 "$m"
mount -o remount,ro,bind "$m"
findmnt -n -o SOURCE,OPTIONS -M "$m"
