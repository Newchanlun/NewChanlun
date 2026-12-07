#!/usr/bin/env bash
set -euo pipefail
WORK="/Volumes/AgentStorage/fm/work/fm-pre-2296-second-scope"
V="/var/tmp/fm-pre-2296-second-scope-volume"
cd "$WORK"
if orb findmnt -n --mountpoint "$V" >/dev/null 2>&1; then
  dev="$(orb findmnt -n --mountpoint "$V" -o SOURCE)"
  case "$dev" in /dev/loop*) ;; *) echo "Unexpected mount source: $dev" >&2; exit 1;; esac
  back="$(orb sudo -n losetup -n --raw --output BACK-FILE "$dev")"
  test "$back" = "$WORK/native.ext4"
  orb sudo -n umount "$V"
  orb rmdir "$V"
fi
rm -f "$WORK/native.ext4"
rm -rf "$WORK/repo"
test ! -e "$WORK/native.ext4" && test ! -e "$WORK/repo" && orb test ! -e "$V"
echo "CLEANUP_OK"
