#!/usr/bin/env bash
set -u
ROOT=/Volumes/AgentStorage/fm/tmp/fm-pre-2634-rebind-2746
START=$(date +%s)
DEADLINE=$((START + 3600))
while true; do
  NOW=$(date +%s)
  ELAPSED=$((NOW - START))
  printf 'poll_time=%s elapsed_seconds=%s\n' "$(date -u +%Y-%m-%dT%H:%M:%SZ)" "$ELAPSED"
  gh api --paginate --slurp "repos/Newchanlun/NewChanlun/commits/212f5b53a0d28aa77d9e3758b81ea7075792da1c/check-runs?per_page=100" > "$ROOT/check_runs.json"
  GH_RC=$?
  printf 'gh_api_exit_code=%s\n' "$GH_RC"
  if [ "$GH_RC" -eq 0 ]; then
    python3 "$ROOT/validate_checks.py" > "$ROOT/validate_checks.log" 2>&1
    VALIDATE_RC=$?
    printf 'validate_checks_exit_code=%s\n' "$VALIDATE_RC"
    FORMAL_STATUS=$(awk '/^\[formal-lab\]/{found=1;next} found && /^id=/{for(i=1;i<=NF;i++) if($i ~ /^status=/){sub(/^status=/,"",$i); print $i}; exit}' "$ROOT/validate_checks.log")
    printf 'formal_lab_status=%s\n' "$FORMAL_STATUS"
    if [ "$FORMAL_STATUS" = "completed" ]; then
      exit "$VALIDATE_RC"
    fi
  fi
  NOW=$(date +%s)
  if [ "$NOW" -ge "$DEADLINE" ]; then
    printf 'wait_result=timeout elapsed_seconds=%s\n' "$((NOW - START))"
    exit 2
  fi
  sleep 30
done
