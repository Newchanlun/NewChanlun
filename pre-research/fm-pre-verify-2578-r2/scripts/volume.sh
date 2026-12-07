#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
v=/var/tmp/fm-pre-verify-2578-r2-volume
test ! -e native.ext4
mkfile -n 14g native.ext4
orb mkfs.ext4 -q -F -m 0 -E lazy_itable_init=1,lazy_journal_init=1 "$PWD/native.ext4"
orb mkdir "$v"
orb sudo -n mount -o loop,nosuid,nodev "$PWD/native.ext4" "$v"
orb sudo -n chown 501:501 "$v"
COPYFILE_DISABLE=1 tar -cf - packages | orb tar -xf - -C "$v"
set +e
orb python3 -I "$PWD/checkout/formal_math/verification/runner/run.py" --repo "$PWD/checkout" --base e83bb2d4b2a9ea36cf0fecad9e558d964f0f6123 --head fb3120ff13bf4cef49e8eca9ff371fcecb9d5c19 --branch decl/ledger-closeout-b --packages "$v/packages" --workdir "$v/gate" >logs/gate.log 2>&1
s=$?; echo "$s" >logs/gate-exit.txt; exit "$s"
