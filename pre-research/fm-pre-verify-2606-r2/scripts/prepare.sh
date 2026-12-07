#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
R=/Users/silencehan/Projects/NewChanlun
H=560ae8a6b5d34972c20583c8ee6acbe5b12e5119
B=703d9e2c18c6b604016e41f6fcc149f0f4abe38e
git clone -q --shared --no-checkout "$R" src
git -C src remote set-url origin https://github.com/Newchanlun/NewChanlun.git
git -C src fetch -q --no-tags origin refs/pull/2606/head refs/heads/main:refs/remotes/origin/main
git -C src sparse-checkout set --no-cone '/formal_math/' '/scripts/fm_env.sh' '/scripts/devskim*' '/.github/devskim*' '/.github/workflows/formal-math.yml' '/docs/chanlun/text/blog/'
git -C src checkout -q --detach "$H"
{ cat src/.git/info/sparse-checkout; jq -r '.files[].path | "/"+.' src/.github/devskim-reviewed-1488.json; } >logs/sparse-patterns.txt
git -C src sparse-checkout set --no-cone --stdin <logs/sparse-patterns.txt
test ! -e src/formal
git -C src show -s --format='%H %P %T' HEAD
git -C src merge-base HEAD origin/main
git -C src diff --numstat "$B" "$H"
git -C src diff "$B" "$H" | git patch-id --stable
git -C src ls-remote origin refs/heads/main refs/pull/2606/head
