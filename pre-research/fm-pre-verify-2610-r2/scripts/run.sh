#!/bin/bash
set -u
cd "$(dirname "$0")/.."
v=/var/tmp/fm-pre-verify-2610-r2
orb python3 -I "$PWD/checkout/formal_math/verification/runner/run.py" --repo "$PWD/checkout" --base dc21f39b075fdc0d91ebd3a45318b6e5c2104220 --head 3a06aad51d54aea8056cec71028733f52b336a7a --branch proof/2604-second-point-candidates --workdir "$v/verified" --packages "$v/packages" >logs/gate.log 2>&1
r=$?; echo "$r" >logs/gate-exit.txt; exit "$r"
