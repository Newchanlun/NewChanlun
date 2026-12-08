#!/usr/bin/env bash
set -euo pipefail
export GIT_TERMINAL_PROMPT=0
cd /var/tmp
mkdir fm-pre-w4-draft-fm30-settled
cd fm-pre-w4-draft-fm30-settled
git -c credential.helper= -c 'credential.helper=!mac gh auth git-credential' \
  clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git repo
cd repo
git config --local credential.helper ''
git config --local --add credential.helper '!mac gh auth git-credential'
git sparse-checkout set formal_math scripts
git checkout --detach 6f8fc4e49a3e7c6f7fbe2ec6d66be443786643f8
git rev-parse HEAD
