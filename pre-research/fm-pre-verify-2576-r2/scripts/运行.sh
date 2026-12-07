#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
b=92813154b5a82427a9604cb2ee24a1e4dbe33925
h=027f207bdb0f78ee78cba0904287a7d8a34bcb46
old=e456bf6dbaeb4e95e6dfeaccd9ac5b151faf9bb2
r=67f766b0ade570bd85369203908e75318a83a669
url=https://github.com/Newchanlun/NewChanlun.git
git ls-remote "$url" refs/heads/main refs/pull/2576/head > logs/开工远端.txt
gh pr view 2576 -R Newchanlun/NewChanlun --json headRefName,headRefOid,baseRefOid,baseRefName > logs/开工绑定.json
gh api repos/Newchanlun/NewChanlun/pulls/2576 --jq .body | tr -d '\r' > PR.md
git init -q checkout
git -C checkout remote add origin "$url"
git -C checkout config remote.origin.promisor true
git -C checkout config remote.origin.partialclonefilter blob:none
git -C checkout fetch -q --depth=25 --filter=blob:none origin "$h" "$b"
git -C checkout sparse-checkout set --no-cone '/formal_math/'
git -C checkout checkout -q --detach "$h"
git -C checkout diff "$b" "$h" | git patch-id --stable > logs/patch_id.txt
git -C checkout rev-list --parents -n1 "$h" > logs/双亲.txt
git -C checkout diff --stat "$old" "$r" > logs/返修统计.txt
git -C checkout diff --name-status acd29594bf85431ada5fe198b5e261c01bff5556 "$b" > logs/主干变更.txt
git -C checkout diff "$old" "$r" > logs/返修差分.txt
git -C checkout merge-base "$b" "$h" > logs/共同祖先.txt
git -C checkout merge-tree --write-tree "$r" "$b" > logs/重合并.txt
git -C checkout rev-parse "$h^{tree}" >> logs/重合并.txt
git -C checkout archive "$b" formal_math >/dev/null
cp -cR /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages "$PWD/packages"
set +e
orb python3 -I "$PWD/checkout/formal_math/verification/runner/run.py" --repo "$PWD/checkout" --base "$b" --head "$h" --branch "$(jq -r .headRefName logs/开工绑定.json)" --packages "$PWD/packages" --workdir /tmp/fm-pre-verify-2576-r2 > logs/gate.log 2>&1
ec=$?
echo "$ec" > logs/gate_exit.txt
exit "$ec"
