#!/usr/bin/env bash
set -euo pipefail
root=/var/tmp/fm-pre-w4-audit-draft-fm82
mkdir "$root"
cd "$root"
git -c credential.helper='!gh auth git-credential' clone --filter=blob:none --no-checkout --depth 1 https://github.com/Newchanlun/NewChanlun.git repo
cd repo
git config credential.helper '!gh auth git-credential'
git sparse-checkout set formal_math scripts docs/chanlun/text/blog
git fetch --depth 1 origin 37cb70ab3d02c490e6c244e5d694de530c5bad6b
git checkout --detach 37cb70ab3d02c490e6c244e5d694de530c5bad6b
