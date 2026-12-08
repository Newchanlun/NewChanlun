#!/usr/bin/env bash
set -eo pipefail
task=/var/tmp/fm-pre-w4-audit-draft-fm83
ship=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-draft-fm83
cd "$task/repo"
export FM_TMPDIR="$task/tmp"
source scripts/fm_env.sh
cd formal_math
modules=(
  Chan.Audit.Separation.Fm83Consol
  Chan.Audit.Separation.Fm83Nest
  Chan.Audit.Separation.Fm83TrendKind
  Chan.Audit.Separation.Fm83Turn
  Chan.Audit.Math.Fm83Return
  Chan.Audit.Separation.Fm83Windows
  Chan.Audit.Math.Fm83NestLiteral
)
if test "$#" -gt 0; then modules=("$@"); fi
rc=0
for mod in "${modules[@]}"; do
  rel="${mod//./\/}.lean"
  mkdir -p "$(dirname "$rel")"
  cp "$ship/draft/formal_math/$rel" "$rel"
  dest=".lake/build/lib/lean/${mod//./\/}.olean"
  mkdir -p "$(dirname "$dest")"
  if lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$dest" "$rel" \
      > "$ship/logs/${mod##*.}.log" 2>&1; then
    printf '%s：退出 0\n' "$rel"
  else
    printf '%s：失败\n' "$rel"
    rc=1
    cat "$ship/logs/${mod##*.}.log"
  fi
done
exit "$rc"

