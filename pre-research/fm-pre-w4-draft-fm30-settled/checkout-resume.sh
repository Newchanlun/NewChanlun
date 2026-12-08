#!/usr/bin/env bash
set -euo pipefail
export GIT_TERMINAL_PROMPT=0
cd /var/tmp/fm-pre-w4-draft-fm30-settled/repo
git -c http.version=HTTP/1.1 sparse-checkout set formal_math scripts
git -c http.version=HTTP/1.1 checkout --detach 6f8fc4e49a3e7c6f7fbe2ec6d66be443786643f8
git rev-parse HEAD
