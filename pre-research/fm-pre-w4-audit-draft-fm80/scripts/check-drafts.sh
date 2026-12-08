#!/usr/bin/env bash
set -euo pipefail
deliver=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-draft-fm80
cd /var/tmp/fm-pre-w4-audit-draft-fm80/repo/formal_math
for src in "$@"; do
  case "$src" in Chan/Audit/*/*.lean|ChanTest/*.lean) ;; *) exit 2 ;; esac
  if git ls-files --error-unmatch "$src" >/dev/null 2>&1; then
    printf '不覆盖基线文件：%s\n' "$src" >&2
    exit 2
  fi
  mkdir -p "$(dirname "$src")"
  cp "$deliver/draft/formal_math/$src" "$src"
done
exec bash "$deliver/scripts/check.sh" "$@"
