#!/usr/bin/env bash
set -euo pipefail
LOG="/Volumes/AgentStorage/fm/tmp/fm-pre-2634-rebind-2706/check_runs.log"
gh api --paginate "repos/Newchanlun/NewChanlun/commits/0982cd2b9fbba2175969222a6e086581dfef2d5e/check-runs?per_page=100" \
  --jq '.check_runs[] | select(.name == "ci-ok" or .name == "DevSkim" or .name == "formal-lab") | {id, name, status, conclusion, app_id: .app.id, started_at, completed_at}' \
  | tee "$LOG"
