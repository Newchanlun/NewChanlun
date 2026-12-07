#!/bin/bash
set -eu
cd "$(dirname "$0")"
# 启动前补齐基线对象，受信执行器禁止按需网络取回。
git -C checkout archive beca2bbd4b39f744ce1a535136cd449c97fa8a3f formal_math > /dev/null
orb python3 -I "$PWD/checkout/formal_math/verification/runner/run.py" --repo "$PWD/checkout" --base beca2bbd4b39f744ce1a535136cd449c97fa8a3f --head f192d08f45fc00d69d4cbb04eac1d1c298883cb1 --branch audit/2558-b7-refutations --workdir /tmp/fm-pre-verify-2573-r1 --packages /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages
