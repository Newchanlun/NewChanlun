#!/usr/bin/env bash
set -u
cd /var/tmp/fm-pre-2634-rebind-2665/repo || exit 1
source scripts/fm_env.sh || exit 1
export LEAN_NUM_THREADS=4

echo "=== 1. admit --check ==="
python3 -I formal_lab/tools/lab.py admit --check
rc_check=$?
echo "admit_check_rc=$rc_check"
echo "git_status_after_admit_check:"
git status --porcelain -- formal_lab/ledger.jsonl

echo "=== 2. admit (recompute verify) ==="
python3 -I formal_lab/tools/lab.py admit
rc_admit=$?
echo "admit_rc=$rc_admit"
echo "git_diff_after_admit:"
git diff -- formal_lab/ledger.jsonl
git diff --quiet -- formal_lab/ledger.jsonl
echo "ledger_unchanged_after_admit_rc=$?"

echo "=== 3. selftest ==="
python3 -I formal_lab/tools/lab.py selftest
rc_selftest=$?
echo "selftest_rc=$rc_selftest"
