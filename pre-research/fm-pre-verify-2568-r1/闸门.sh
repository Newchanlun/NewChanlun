#!/bin/bash
set -u
cd "$(dirname "$0")"
orb python3 -I "$PWD/checkout/formal_math/verification/runner/run.py" --repo "$PWD/checkout" --base ffa1f20a528b31c8e71a733b2d13e6b1436b5ecb --head fdd0948895bb9553ca115791d0e28dbb05bb3919 --branch proof/2565-divergence-limits --workdir /tmp/fm-pre-verify-2568-r1-full --packages /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages > 闸门.log 2>&1
rc=$?; echo "$rc" > 闸门退出.txt; exit "$rc"
