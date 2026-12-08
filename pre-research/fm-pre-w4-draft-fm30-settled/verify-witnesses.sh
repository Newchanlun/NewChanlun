#!/usr/bin/env bash
set -eo pipefail
root=/var/tmp/fm-pre-w4-draft-fm30-settled
art=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm30-settled
cd "$root/repo"
export FM_TMPDIR="$root/tmp"
source scripts/fm_env.sh
set -u
cd formal_math
dest=ChanTest/Fm30SettledWitnesses.lean
cp "$art/Fm30SettledWitnesses.lean" "$dest"
cmp "$art/Fm30SettledStmts.lean" Chan/Proofs/Fm30SettledStmts.lean
paths=( "$PWD"/.lake/build/lib/lean "$PWD"/.lake/packages/*/.lake/build/lib/lean )
LEAN_PATH=$(IFS=:; printf '%s' "${paths[*]}") \
  lean -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -o .lake/build/lib/lean/ChanTest/Fm30SettledWitnesses.olean "$dest"
printf '两份草稿类型检查通过。四条见证通过 decide +kernel。\n'
