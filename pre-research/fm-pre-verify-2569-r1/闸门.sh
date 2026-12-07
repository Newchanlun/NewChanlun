#!/bin/bash
set -eu
cd "$(dirname "$0")"
# 启动前补齐基线对象，受信执行器禁止按需网络取回。
git -C checkout archive ffa1f20a528b31c8e71a733b2d13e6b1436b5ecb formal_math > /dev/null
orb python3 -I "$PWD/checkout/formal_math/verification/runner/run.py" --repo "$PWD/checkout" --base ffa1f20a528b31c8e71a733b2d13e6b1436b5ecb --head 1734b707339e363b973e74fefc54b77cd6653772 --branch decl/2558-literal-ledger --workdir /tmp/fm-pre-verify-2569-r1 --packages /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages
