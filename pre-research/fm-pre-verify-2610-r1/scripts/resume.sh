#!/bin/bash
set -u
cd "$(dirname "$0")/.."
v=/var/tmp/fm-pre-verify-2610-r1
orb python3 -I "$PWD/checkout/formal_math/verification/runner/run.py" --repo "$PWD/checkout" --base 922986af6a5e4fe707e261bd48fec89e9b8a0c7c --head f91b3d5849d928479d208386f020ca1337db854e --branch proof/2604-second-point-candidates --workdir "$v/verified" --packages "$v/packages" >logs/gate.log 2>&1
r=$?; echo "$r" >logs/gate-exit.txt; exit "$r"
