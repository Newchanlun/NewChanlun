#!/bin/bash
set -u
cd "$(dirname "$0")"
orb python3 -I "$PWD/checkout/formal_math/verification/runner/run.py" --repo "$PWD/checkout" --base 7e2a35d9e7dbc5571fd6dfb12827b022a866c95a --head e1016052a220d6011b0ba1be329f5f51d5e20f79 --branch proof/2560-pen-invariants --workdir /tmp/fm-pre-verify-2571-r2-gate --packages /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages > 闸门.log 2>&1
rc=$?
echo "$rc" > 闸门退出码.txt
exit "$rc"
