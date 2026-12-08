#!/usr/bin/env bash
set -euo pipefail
cd /var/tmp/fm-pre-w4-audit-draft-fm84/repo/formal_math
awk '
/^- id:/ {x=$3; gsub(/"/,"",x); split(x,a,"-"); active=(a[2]>=24&&a[2]<=40)}
active && (/^- id:/ || /^  (title|audit_status|target_audit_status|target_modules|literal_lean_defs):/ || /^    - Chan/) {print}
' formalization.yaml
