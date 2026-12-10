#!/usr/bin/env bash
set -euo pipefail

export GIT_PAGER=cat
export PAGER=cat

SUBJECT="$1"
shift

orb -m ubuntu bash -lc '
set -euo pipefail
cd /var/tmp/fm-pre-w4-l1-fm51/repo
SUBJ="$1"
shift
git --no-pager add "$@"
git --no-pager -c user.name="逢亮" -c user.email="221749430+xy7365527-lang@users.noreply.github.com" \
  commit -m "$SUBJ" -m "作者模型：gemini-4-neon。"
git --no-pager rev-parse HEAD
' -- "$SUBJECT" "$@"
