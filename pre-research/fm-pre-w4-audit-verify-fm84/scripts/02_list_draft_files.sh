#!/usr/bin/env bash
set -euo pipefail

REF="c16c5d9a2cd661aeec3c69fe44473f65f0206f37"
ROOT="pre-research/fm-pre-w4-audit-draft-fm84/draft/formal_math"

walk() {
  local path="$1"
  gh api "repos/Newchanlun/NewChanlun/contents/${path}?ref=${REF}" --jq '.[] | "\(.type)\t\(.path)"' | while IFS=$'\t' read -r typ p; do
    if [ "$typ" = "dir" ]; then
      walk "$p"
    else
      echo "$p"
    fi
  done
}

walk "$ROOT" | sort
