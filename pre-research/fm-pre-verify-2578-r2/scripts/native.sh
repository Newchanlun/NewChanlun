#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
dst=/var/tmp/fm-pre-verify-2578-r2-packages
orb test ! -e "$dst"
orb cp -a "$PWD/packages" "$dst"
set +e
orb python3 -I "$PWD/checkout/formal_math/verification/runner/run.py" --repo "$PWD/checkout" --base e83bb2d4b2a9ea36cf0fecad9e558d964f0f6123 --head fb3120ff13bf4cef49e8eca9ff371fcecb9d5c19 --branch decl/ledger-closeout-b --packages "$dst" --workdir /tmp/fm-pre-verify-2578-r2-native >logs/gate.log 2>&1
s=$?; echo "$s" >logs/gate-exit.txt; exit "$s"
