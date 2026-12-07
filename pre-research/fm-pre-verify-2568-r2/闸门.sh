#!/bin/bash
set -u
cd "$(dirname "$0")"
orb python3 -I "$PWD/checkout/formal_math/verification/runner/run.py" --repo "$PWD/checkout" --base ffa1f20a528b31c8e71a733b2d13e6b1436b5ecb --head 99d131772b3d81f861954268bcaf5eaebfb780bd --branch proof/2565-divergence-limits --workdir /tmp/fm-pre-verify-2568-r2-bound --packages /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages > 闸门.log 2>&1
rc=$?; echo "$rc" > 闸门退出.txt; exit "$rc"
