#!/usr/bin/env bash
set -euo pipefail

OUT="/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm51"
cp "${OUT}/inputs/Fm51Stmts.revised.lean" "${OUT}/Fm51Stmts.lean"
cp "${OUT}/inputs/Fm51Witnesses.revised.lean" "${OUT}/Fm51Witnesses.lean"

shasum -a 256 "${OUT}/Fm51Stmts.lean" "${OUT}/Fm51Witnesses.lean"

# Final verification directly against the delivered files, then unmount and remove /var/tmp/fm-pre-w4-rev-fm51
orb -m ubuntu bash -lc '
set -euo pipefail
OUT_MNT="/mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm51"
cd /var/tmp/fm-pre-w4-rev-fm51/repo
source scripts/fm_env.sh
cd formal_math

lake env lean "${OUT_MNT}/Fm51Stmts.lean" > "${OUT_MNT}/logs/final_typecheck_stmts.log" 2>&1
lake env lean -DwarningAsError=true "${OUT_MNT}/Fm51Witnesses.lean" > "${OUT_MNT}/logs/final_typecheck_witnesses.log" 2>&1
echo "FINAL_DELIVERED_TYPECHECK=OK"

cd /var/tmp
MNT="/var/tmp/fm-pre-w4-rev-fm51/repo/formal_math/.lake/packages"
if findmnt -n "$MNT" >/dev/null 2>&1; then
  sudo umount "$MNT"
fi

if findmnt -R /var/tmp/fm-pre-w4-rev-fm51 >/dev/null 2>&1; then
  echo "ERROR: mount point still active under /var/tmp/fm-pre-w4-rev-fm51" >&2
  exit 1
fi
echo "MOUNT_VERIFIED_GONE=OK"

rm -rf /var/tmp/fm-pre-w4-rev-fm51
test ! -e /var/tmp/fm-pre-w4-rev-fm51
echo "CLEANUP_OK=1"
'
