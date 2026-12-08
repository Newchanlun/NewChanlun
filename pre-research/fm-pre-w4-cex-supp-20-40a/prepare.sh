#!/bin/bash
set -euo pipefail
cd /var/tmp/fm-pre-w4-cex-supp-20-40a/repo
base=37cb70ab3d02c490e6c244e5d694de530c5bad6b
c=130bb38e6ed8d9d2e506a44f45c12b4ce156a8f5
p=745259cd300ec6a11c1107604278fb275f2c00fb
git sparse-checkout set formal_math scripts
git fetch --no-tags origin "$c" "$p"
git switch -c review/cex-supp "$base"
for h in "$c" "$p"; do
  test "$(git merge-base "$base" "$h")" = "$base"
  git diff --name-status "$base" "$h"
  git -c user.name='形式化独立核验' -c user.email='review@invalid.example' merge --no-edit "$h"
done
git rev-parse HEAD
git status --short
