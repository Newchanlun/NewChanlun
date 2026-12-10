#!/usr/bin/env bash
set -euo pipefail

export GIT_PAGER=cat
export PAGER=cat

orb -m ubuntu bash -lc '
set -euo pipefail
cd /var/tmp/fm-pre-w4-l1-fm51/repo
source scripts/fm_env.sh
cd formal_math
findmnt /var/tmp/fm-pre-w4-l1-fm51/repo/formal_math/.lake/packages >/dev/null
LEAN_NUM_THREADS=4 lake --offline build --wfail "$@"
' -- "$@"
