#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
h=fb3120ff13bf4cef49e8eca9ff371fcecb9d5c19
b=e83bb2d4b2a9ea36cf0fecad9e558d964f0f6123
git init -q checkout
git -C checkout remote add origin https://github.com/Newchanlun/NewChanlun.git
git -C /Users/silencehan/Projects/NewChanlun rev-parse --path-format=absolute --git-path objects > checkout/.git/objects/info/alternates
cd checkout
git fetch --depth=6 --filter=blob:none origin "$h" "$b"
git sparse-checkout set --no-cone '/formal_math/' '/scripts/*devskim*' '/.github/devskim*.json'
git checkout -q --detach "$h"
git diff "$b" "$h" | git patch-id --stable
git diff --name-only "$b" "$h"
git show -s --format='%H %P %T'
git diff --name-only 9e658f8e "$b"
git merge-tree --write-tree HEAD^1 "$b"
git rev-parse HEAD:formal_math HEAD^1:formal_math
cd ..
cp -cR /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages packages
set +e
orb python3 -I "$PWD/checkout/formal_math/verification/runner/run.py" --repo "$PWD/checkout" --base "$b" --head "$h" --branch decl/ledger-closeout-b --packages "$PWD/packages" --workdir /tmp/fm-pre-verify-2578-r2 >logs/gate.log 2>&1
echo "$?" >logs/gate-exit.txt
