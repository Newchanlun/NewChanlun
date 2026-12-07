#!/bin/bash
set -eu -o pipefail
cd "$(dirname "$0")/.."
A=$PWD
V=/var/tmp/fm-pre-2597-audit-native
C=/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112
test ! -e native.ext4
orb test ! -e "$V"
mkfile -n 10g native.ext4
orb mkfs.ext4 -q -F -m 0 "$A/native.ext4"
orb mkdir -m 700 "$V"
orb sudo -n mount -o loop,nosuid,nodev "$A/native.ext4" "$V"
orb sudo -n chown "$(orb id -u):$(orb id -g)" "$V"
orb chmod 700 "$V"
(cd "$C"; COPYFILE_DISABLE=1 tar -cf - packages/*/.lake/build/lib/lean) | orb tar --warning=no-unknown-keyword -xf - -C "$V"
orb findmnt -no TARGET,FSTYPE -T "$V/packages" >logs/fs.log
orb mkdir "$V/src"
orb cp -R "$A/checkout/formal_math/Chan" "$A/checkout/formal_math/ChanTest" "$A/checkout/pre-research/fm-pre-2597-second/lean/Research2597" "$V/src"
orb bash -c 'cd "$1/src"; python3 "$2/scripts/build.py" "$2/logs" Research2597.AxiomsCheck ChanTest.Closeout2320Regressions' _ "$V" "$A"
