#!/usr/bin/env bash
set -euo pipefail

orb -m ubuntu bash -lc '
set -euo pipefail
cd /var/tmp/fm-pre-w4-cex-fm31/repo
source scripts/fm_env.sh
cd formal_math

ADIR=/var/tmp/fm-pre-w4-cex-fm31/audit_revised
rm -rf "$ADIR"
mkdir -p "$ADIR"
cp /mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm31/Fm31Stmts.revised.lean "$ADIR/Fm31Stmts.lean"
cp /mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm31/Fm31Stmts.additions.lean "$ADIR/Fm31StmtsAdditions.lean"

echo "=== Typechecking Fm31Stmts.revised.lean ==="
lake env lean -R "$ADIR" -o "$ADIR/Fm31Stmts.olean" "$ADIR/Fm31Stmts.lean" 2>&1 | tee /mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm31/logs/typecheck-revised.log

echo "=== Typechecking Fm31Stmts.additions.lean ==="
LEAN_PATH="$ADIR:$(lake env printenv LEAN_PATH)" lake env lean -R "$ADIR" -o "$ADIR/Fm31StmtsAdditions.olean" "$ADIR/Fm31StmtsAdditions.lean" 2>&1 | tee /mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm31/logs/typecheck-additions.log
'

shasum -a 256 /Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm31/Fm31Stmts.revised.lean /Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm31/Fm31Stmts.additions.lean
