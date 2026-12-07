#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
v=/var/tmp/fm-pre-verify-2578-r3-volume
test ! -e native.ext4
mkfile -n 14g native.ext4
orb mkfs.ext4 -q -F -m 0 -E lazy_itable_init=1,lazy_journal_init=1 "$PWD/native.ext4"
orb mkdir "$v"
orb sudo -n mount -o loop,nosuid,nodev "$PWD/native.ext4" "$v"
orb sudo -n chown 501:501 "$v"
COPYFILE_DISABLE=1 tar -C /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112 -cf - packages | orb tar -xf - -C "$v"
set +e
orb python3 -I "$PWD/checkout/formal_math/verification/runner/run.py" --repo "$PWD/checkout" --base 516dffdba7730b720781d47d93cebe271424a9f7 --head 643d65307da642edea17d4fb29d635f9876b98fa --branch decl/ledger-closeout-b --packages "$v/packages" --workdir "$v/gate" >logs/gate.log 2>&1
s=$?; echo "$s" >logs/gate-exit.txt; exit "$s"
