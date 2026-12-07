#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
orb bash -c 'set -eu; v=/var/tmp/fm-pre-2296-seal-audit-volume; p="$v/gate/audited/.lake/build/lib/lean"; for i in "$v"/packages/*/.lake/build/lib/lean; do p="$p:$i";done; export LEAN_PATH="$p"; cd "$1"; "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" scripts/contract-tests.lean' _ "$PWD"
