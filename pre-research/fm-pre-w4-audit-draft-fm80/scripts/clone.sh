#!/usr/bin/env bash
set -euo pipefail
cd /var/tmp
mkdir fm-pre-w4-audit-draft-fm80
cd fm-pre-w4-audit-draft-fm80
df -h .
mkdir -m 700 git-credential
cat > git-credential/gh <<'HELPER'
#!/bin/sh
exec gh auth git-credential "$@"
HELPER
chmod 700 git-credential/gh
git -c credential.helper= -c credential.helper='!gh auth git-credential' clone --filter=blob:none --no-checkout --depth 1 https://github.com/Newchanlun/NewChanlun.git repo
cd repo
git config credential.helper '!gh auth git-credential'
git sparse-checkout set formal_math scripts docs/chanlun/text/blog
git fetch --depth 1 origin 37cb70ab3d02c490e6c244e5d694de530c5bad6b
git checkout --detach 37cb70ab3d02c490e6c244e5d694de530c5bad6b
