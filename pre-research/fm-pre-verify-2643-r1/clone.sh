#!/bin/bash
set -eu
cd /var/tmp/fm-pre-verify-2643-r1
git -c credential.helper='!mac /opt/homebrew/bin/gh auth git-credential' clone --filter=blob:none --no-checkout --single-branch --branch proof/fm-w4-batch1b --depth 8 https://github.com/Newchanlun/NewChanlun.git repo
cd repo
git config credential.helper '!mac /opt/homebrew/bin/gh auth git-credential'
git sparse-checkout set formal_math scripts docs/chanlun/text/blog
git checkout --detach 9a120fdc3f69ea4256afaa41f14f261ca90f85dc
