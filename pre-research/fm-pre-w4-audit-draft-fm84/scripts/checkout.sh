#!/usr/bin/env bash
set -euo pipefail
base=37cb70ab3d02c490e6c244e5d694de530c5bad6b
root=/var/tmp/fm-pre-w4-audit-draft-fm84
mkdir "$root"
cd "$root"
export GIT_TERMINAL_PROMPT=0
git -c credential.helper='!gh auth git-credential' clone --filter=blob:none --no-checkout --depth 1 https://github.com/Newchanlun/NewChanlun.git repo
cd repo
git config credential.helper '!gh auth git-credential'
git sparse-checkout set formal_math scripts docs/chanlun/text/blog
git fetch --depth 1 origin "$base"
git checkout --detach "$base"
git rev-parse HEAD
