#!/usr/bin/env bash
set -euo pipefail
cd /var/tmp/fm-pre-w4-audit-draft-fm83
export GIT_CONFIG_COUNT=2
export GIT_CONFIG_KEY_0=credential.helper GIT_CONFIG_VALUE_0=
export GIT_CONFIG_KEY_1=credential.helper GIT_CONFIG_VALUE_1='!mac gh auth git-credential'
export GIT_TERMINAL_PROMPT=0
git clone --filter=blob:none --no-checkout --depth 1 https://github.com/Newchanlun/NewChanlun.git repo
cd repo
git sparse-checkout set formal_math scripts docs/chanlun/text/blog
git fetch --depth 1 origin 37cb70ab3d02c490e6c244e5d694de530c5bad6b
git checkout --detach 37cb70ab3d02c490e6c244e5d694de530c5bad6b
git rev-parse HEAD
