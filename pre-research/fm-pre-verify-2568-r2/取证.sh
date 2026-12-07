#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
url=https://github.com/Newchanlun/NewChanlun.git
git ls-remote "$url" refs/heads/main refs/pull/2568/head > 开工绑定.txt
gh api repos/Newchanlun/NewChanlun/pulls/2568 --jq '.body' > PR.md
gh api repos/Newchanlun/NewChanlun/issues/2565 --jq '.body' > 票2565.md
git init -q checkout
git -C checkout remote add origin "$url"
git -C checkout config remote.origin.promisor true
git -C checkout config remote.origin.partialclonefilter blob:none
git -C checkout fetch --quiet --no-tags --depth=5 --filter=blob:none origin refs/pull/2568/head:refs/heads/proof/2565-divergence-limits refs/heads/main:refs/remotes/origin/main
git -C checkout sparse-checkout init --no-cone
git -C checkout sparse-checkout set --no-cone '/formal_math/' '/.github/' '/scripts/' '/.sandcastle/' '/CODEOWNERS' '/AGENTS.md'
git -C checkout checkout -q --detach 99d131772b3d81f861954268bcaf5eaebfb780bd
