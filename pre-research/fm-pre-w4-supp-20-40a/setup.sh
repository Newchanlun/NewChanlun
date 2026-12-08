#!/usr/bin/env bash
set -euo pipefail
d=/var/tmp/fm-pre-w4-supp-20-40a
mkdir "$d"
export GIT_TERMINAL_PROMPT=0
git clone --filter=blob:none --no-checkout --single-branch https://github.com/Newchanlun/NewChanlun.git "$d/repo"
cd "$d/repo"
git sparse-checkout set formal_math scripts
git fetch --filter=blob:none origin proof/fm-w4-fm20-center-basics proof/fm-w4-fm40a-proxy-kernel
git switch -c supp-20-40a 37cb70ab3d02c490e6c244e5d694de530c5bad6b
git -c user.name=FM -c user.email=fm@localhost merge --no-edit 130bb38e6ed8d9d2e506a44f45c12b4ce156a8f5
git -c user.name=FM -c user.email=fm@localhost merge --no-edit 745259cd300ec6a11c1107604278fb275f2c00fb
git log -3 --format='%H %s'
