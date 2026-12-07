#!/bin/bash
set -u
cd "$(dirname "$0")"
orb python3 -I "$PWD/checkout/formal_math/verification/runner/run.py" --repo "$PWD/checkout" --base ffa1f20a528b31c8e71a733b2d13e6b1436b5ecb --head ba4eb31cf324640f69203aeb2aaec7a25c53b31f --branch proof/2560-pen-invariants --workdir /tmp/fm-pre-verify-2571-r1 --packages /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages > 闸门.log 2>&1
rc=$?
echo "$rc" > 闸门退出码.txt
exit "$rc"
