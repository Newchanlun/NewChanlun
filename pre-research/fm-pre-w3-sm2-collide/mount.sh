#!/usr/bin/env bash
set -eu
DST="$PWD/formal_math/.lake/packages"
mkdir -p "$DST"
sudo mount --bind /Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0 "$DST"
sudo mount -o remount,ro,bind "$DST"
findmnt --mountpoint "$DST" -o TARGET,OPTIONS
