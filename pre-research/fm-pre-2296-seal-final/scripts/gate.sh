#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
h=dacdab9ead1f96e4abd55bf39a8cc9207fd17d37
test "$(git -C checkout rev-parse HEAD)" = "$h"
v=/var/tmp/fm-pre-2296-seal-final
orb mkdir -m 700 "$v"
orb truncate -s 14G "$v/native.ext4"
orb mkfs.ext4 -q -F -m 0 -E lazy_itable_init=1,lazy_journal_init=1 "$v/native.ext4"
orb mkdir -m 700 "$v/volume"
orb sudo -n mount -o loop,nosuid,nodev "$v/native.ext4" "$v/volume"
orb sudo -n chown 501:501 "$v/volume"
orb chmod 700 "$v/volume"
COPYFILE_DISABLE=1 tar -C /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112 -cf - packages | orb tar -xf - -C "$v/volume"
orb findmnt -n -o TARGET,SOURCE,FSTYPE -T "$v/volume/packages" >logs/packages-fs.txt
set +e
orb python3 -I "$PWD/checkout/formal_math/verification/runner/run.py" --repo "$PWD/checkout" --base "$h" --head "$h" --branch proof/fm-pre-2296-seal-final --packages "$v/volume/packages" --workdir "$v/volume/gate" >logs/gate.log 2>&1
r=$?
echo "$r" >logs/gate-exit.txt
exit "$r"
