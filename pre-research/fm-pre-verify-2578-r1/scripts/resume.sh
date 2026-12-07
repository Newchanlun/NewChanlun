#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
b=9e658f8ed2a578e534bd7bb80ae3526a41069411
h=405150ee0945d1abb09605c6a32bf6f02a71e9d1
cd checkout
git -C /Users/silencehan/Projects/NewChanlun rev-parse --path-format=absolute --git-path objects >.git/objects/info/alternates
git checkout -q --detach "$h"
git merge-base "$b" "$h"
git diff "$b" "$h" | git patch-id --stable
git diff --name-status "$b" "$h"
git diff "$b" "$h" > ../sources/diff.txt
cd ..
cp -cR /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages packages
set +e
orb python3 -I "$PWD/checkout/formal_math/verification/runner/run.py" --repo "$PWD/checkout" --base "$b" --head "$h" --branch "$(jq -r .headRefName sources/pr.json)" --packages "$PWD/packages" --workdir /tmp/fm-pre-verify-2578-r1 >logs/gate.log 2>&1
s=$?; echo "$s" >logs/gate-exit.txt; exit "$s"
