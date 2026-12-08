#!/usr/bin/env bash
set -eo pipefail
task=/var/tmp/fm-pre-w4-audit-draft-fm83
ship=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-draft-fm83
cd "$task/repo"
export FM_TMPDIR="$task/tmp"
source scripts/fm_env.sh
cd formal_math
case "$1" in
  deps)
    shift
    lake env python3 "$ship/scripts/build-local.py" "$@"
    ;;
  check)
    shift
    for rel in "$@"; do
      if test -f "$ship/draft/formal_math/$rel"; then
        mkdir -p "$(dirname "$rel")"
        cp "$ship/draft/formal_math/$rel" "$rel"
      fi
      printf '验证 %s\n' "$rel"
      lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false "$rel"
    done
    ;;
esac

