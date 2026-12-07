#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
b=acd29594bf85431ada5fe198b5e261c01bff5556
h=e456bf6dbaeb4e95e6dfeaccd9ac5b151faf9bb2
# 首次调用前在工作目录单独执行 cp -cR，只写独占副本。
git -C checkout fetch -q --depth=20 --filter=blob:none origin refs/pull/2576/head refs/heads/main
git -C checkout archive "$b" formal_math >/dev/null
git -C checkout diff "$b" "$h" | git patch-id --stable > logs/patch_id.txt
git -C checkout diff --numstat "$b" "$h" > logs/paths.txt
git -C checkout merge-base "$b" "$h" > logs/merge_base.txt
set +e
orb python3 -I "$PWD/checkout/formal_math/verification/runner/run.py" --repo "$PWD/checkout" --base "$b" --head "$h" --branch proof/2570-direction-readers --packages "$PWD/packages" --workdir /tmp/fm-pre-verify-2576-r1 > logs/gate.log 2>&1
echo $? > logs/gate_exit.txt
