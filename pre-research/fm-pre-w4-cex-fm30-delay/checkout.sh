#!/bin/bash
set -euo pipefail
cd /var/tmp/fm-pre-w4-cex-fm30-delay/repo
export GIT_TERMINAL_PROMPT=0
git config --local credential.helper '!gh auth git-credential'
git sparse-checkout set formal_math scripts
git checkout --detach 25f7bebb53895d491a4618eede89bb391db47676
git rev-parse HEAD
