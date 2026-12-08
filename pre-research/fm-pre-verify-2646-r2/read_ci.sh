#!/bin/bash
set -euo pipefail
repo=Newchanlun/NewChanlun
h=396e3232616b7fea5cf39b066b63e27ef42913ef
retryread(){ local j; for j in 1 2 3 4 5; do "$@" && return; sleep "$j"; done; return 1; }
check(){ gh api repos/$repo/commits/$h/check-runs --paginate --jq '.check_runs[] | select(.name=="formal-math-pr") | {name,app:.app.id,head_sha,status,conclusion,id,details_url}' > check.log; }
gate(){ gh run view 48018016031 --repo "$repo" --job 147311762584 --log | sed -nE 's/.*Z (FM(_CI)? (PREFLIGHT_OK|MODE|RUNNER|STEP [1-7]|RESULT|GREEN).*)/\1/p' > gate.log && test -s gate.log; }
retryread check
retryread gate
