#!/usr/bin/env bash
set -eo pipefail
root=/var/tmp/fm-pre-w4-draft-fm30-settled
art=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm30-settled
cd "$root/repo"
export FM_TMPDIR="$root/tmp"
source scripts/fm_env.sh
set -u
cd formal_math
cp "$art/Fm30SettledStmts.lean" Chan/Proofs/Fm30SettledStmts.lean
cp "$art/Fm30SettledWitnesses.lean" ChanTest/Fm30SettledWitnesses.lean
python3 "$art/compile.py"
