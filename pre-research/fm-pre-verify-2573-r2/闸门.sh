#!/bin/bash
set -eu
cd "$(dirname "$0")"
# 启动前补齐基线对象，受信执行器禁止按需网络取回。
git -C checkout archive 5231e791b9d0a748838fde20c330745b259206b4 formal_math > /dev/null
orb python3 -I "$PWD/checkout/formal_math/verification/runner/run.py" --repo "$PWD/checkout" --base 5231e791b9d0a748838fde20c330745b259206b4 --head 708071162e10256d67ff8e477557bfba8732d4f2 --branch audit/2558-b7-refutations --workdir /tmp/fm-pre-verify-2573-r2 --packages /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages
