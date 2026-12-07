#!/bin/bash
set -euxo pipefail
a=92813154b5a82427a9604cb2ee24a1e4dbe33925
v=3c5aaef0a1008aedd2d4b403cdf5f78387840d69
b=fcaa14a160bbba3ed13806c229c2c3a16f1ff14c
h=44cf3066cc750523b5e7755cb6bd0c717c571230
url=https://github.com/Newchanlun/NewChanlun.git
git ls-remote "$url" refs/heads/main refs/pull/2576/head
gh pr view 2576 -R Newchanlun/NewChanlun --json headRefName,headRefOid,baseRefOid,baseRefName,body > pr.json
jq -jr .body pr.json > PR.md
diff -u ../fm-pre-verify-2576-r5/PR.md PR.md > 正文差分.txt || test $? = 1
git init -q checkout
cd checkout
git remote add origin "$url"
git config remote.origin.promisor true
git config remote.origin.partialclonefilter blob:none
git fetch -q --depth=16 --filter=blob:none origin "$h" "$b"
git sparse-checkout set --no-cone '/formal_math/'
git checkout -q --detach "$h"
git merge-base --is-ancestor "$a" "$b"
git rev-list --parents -n1 "$h"
git diff --raw -z --no-renames --no-abbrev "$b" "$h" > ../new.raw
git diff --raw -z --no-renames --no-abbrev "$a" "$v" > ../old.raw
cmp ../new.raw ../old.raw
git diff "$b" "$h" | git patch-id --stable
git merge-tree --write-tree "$v" "$b"
git rev-parse "$h^{tree}" "$h:formal_math" "$v:formal_math"
git diff --name-only "$a" "$b"
git diff --stat "$b" "$h"
git archive "$b" formal_math >/dev/null
cd ..
cp -cR /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages packages
orb python3 -I "$PWD/checkout/formal_math/verification/runner/run.py" --repo "$PWD/checkout" --base "$b" --head "$h" --branch "$(jq -r .headRefName pr.json)" --packages "$PWD/packages" --workdir /tmp/fm-pre-verify-2576-r6 > gate.log 2>&1
