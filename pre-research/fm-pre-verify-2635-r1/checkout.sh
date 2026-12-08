#!/usr/bin/env bash
set -euo pipefail
export GIT_CONFIG_COUNT=1
export GIT_CONFIG_KEY_0=credential.helper
export GIT_CONFIG_VALUE_0='!mac /opt/homebrew/bin/gh auth git-credential'
git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git repo
cd repo
git config credential.helper "$GIT_CONFIG_VALUE_0"
git sparse-checkout set formal_math scripts docs/chanlun/text/blog
git checkout --detach 25f7bebb53895d491a4618eede89bb391db47676
sed -n '/Mac 并行闸门/,+64p' formal_math/verification/runner/README.md
cat scripts/fm_env.sh
