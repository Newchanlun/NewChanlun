#!/usr/bin/env bash
set -euo pipefail
WORK="/Volumes/AgentStorage/fm/work/fm-pre-2296-second-scope"
V="/var/tmp/fm-pre-2296-second-scope-volume"
cd "$WORK"
test ! -e native.ext4
orb test ! -e "$V"
mkfile -n 14g native.ext4
orb mkfs.ext4 -q -F -m 0 -E lazy_itable_init=1,lazy_journal_init=1 "$WORK/native.ext4"
orb mkdir -m 700 "$V"
orb sudo -n mount -o loop,nosuid,nodev "$WORK/native.ext4" "$V"
orb sudo -n chown 501:501 "$V"
orb chmod 700 "$V"
COPYFILE_DISABLE=1 tar -C /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112 -cf - packages | orb tar -xf - -C "$V"
orb findmnt -n -o TARGET,FSTYPE -T "$V/packages" > "$WORK/logs/packages_fs.txt"
cat "$WORK/logs/packages_fs.txt"
