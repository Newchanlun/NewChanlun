#!/bin/bash
set -eu -o pipefail
cd "$(dirname "$0")/.."
v=/var/tmp/fm-pre-2296-seal-review-volume
h=4f151271be6c716cac7cea797d02f02b5a54b4cd
test ! -e native.ext4
orb test ! -e "$v"
mkfile -n 14g native.ext4
orb mkfs.ext4 -q -F -m 0 -E lazy_itable_init=1,lazy_journal_init=1 "$PWD/native.ext4"
orb mkdir -m 700 "$v"
orb sudo -n mount -o loop,nosuid,nodev "$PWD/native.ext4" "$v"
orb sudo -n chown 501:501 "$v"
orb chmod 700 "$v"
COPYFILE_DISABLE=1 tar -C /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112 -cf - packages | orb tar -xf - -C "$v"
orb findmnt -n -o TARGET,FSTYPE -T "$v/packages" >logs/packages-fs.txt
set +e
orb python3 -I "$PWD/checkout/formal_math/verification/runner/run.py" --repo "$PWD/checkout" --base "$h" --head "$h" --branch proof/fm-pre-2296-seal-review --packages "$v/packages" --workdir "$v/gate" >logs/gate.log 2>&1
r=$?
echo "$r" >logs/gate-exit.txt
exit "$r"
