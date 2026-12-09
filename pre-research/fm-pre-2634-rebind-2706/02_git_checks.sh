#!/usr/bin/env bash
set -uo pipefail

REPO="/var/tmp/fm-pre-2634-rebind-2706/repo"
LOG="/mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-2634-rebind-2706/git_checks.log"

VERIFIED_HEAD="3c4ccd2bf01152453e6cf2f9a789ae092a6ba512"
VERIFIED_BASE="a7d34a231e55075ebb8886ba50d5214f4a81d9f2"
NEW_HEAD="0982cd2b9fbba2175969222a6e086581dfef2d5e"
NEW_BASE="1603cfa04e30afed960cab17f53e6468de7b2b9e"
EXPECTED_PATCH_ID="8a130ee9e863b3040475b96cead2a3409dca3bce"

exec > >(tee "$LOG") 2>&1
cd "$REPO" || exit 1

echo "=== ITEM 1: LINEAGE ==="
for pair in \
  "$VERIFIED_BASE:$VERIFIED_HEAD" \
  "$VERIFIED_HEAD:$NEW_HEAD" \
  "$NEW_BASE:$NEW_HEAD" \
  "$VERIFIED_BASE:$NEW_BASE"
do
  a="${pair%%:*}"
  b="${pair##*:}"
  git merge-base --is-ancestor "$a" "$b"
  echo "is-ancestor $a $b -> exit=$?"
done

REMOTE_MAIN=$(git ls-remote origin refs/heads/main)
RC_LS=$?
echo "ls-remote origin refs/heads/main (exit=$RC_LS): $REMOTE_MAIN"
REMOTE_MAIN_SHA=$(printf '%s\n' "$REMOTE_MAIN" | awk '{print $1}')
echo "remote_main_sha=$REMOTE_MAIN_SHA expected=$NEW_BASE match=$([ "$REMOTE_MAIN_SHA" = "$NEW_BASE" ] && echo YES || echo NO)"

echo ""
echo "=== ITEM 2: DIFF SURFACE & PATCH-ID ==="
echo "--- name-only new_base..new_head ---"
git diff --name-only "$NEW_BASE" "$NEW_HEAD"
echo "exit=$?"

RAW_NEW=$(mktemp)
RAW_OLD=$(mktemp)
git diff --raw --no-renames --no-abbrev "$NEW_BASE" "$NEW_HEAD" > "$RAW_NEW"
RC_RN=$?
git diff --raw --no-renames --no-abbrev "$VERIFIED_BASE" "$VERIFIED_HEAD" > "$RAW_OLD"
RC_RO=$?
cmp -s "$RAW_NEW" "$RAW_OLD"
RC_CMP=$?
echo "diff --raw exit_new=$RC_RN exit_old=$RC_RO cmp_exit=$RC_CMP"
cat "$RAW_NEW"
rm -f "$RAW_NEW" "$RAW_OLD"

PATCH_ID_OUT=$(git diff "$NEW_BASE" "$NEW_HEAD" | git patch-id --stable)
RC_PID=$?
ACTUAL_PID=$(printf '%s\n' "$PATCH_ID_OUT" | awk '{print $1}')
echo "patch-id (exit=$RC_PID): $PATCH_ID_OUT"
echo "patch-id match=$([ "$ACTUAL_PID" = "$EXPECTED_PATCH_ID" ] && echo YES || echo NO)"

echo ""
echo "=== ITEM 3: BASE ADVANCE TOUCHES ==="
echo "--- formal_lab scripts ---"
git diff --name-only "$VERIFIED_BASE" "$NEW_BASE" -- formal_lab scripts
echo "exit=$?"
echo "--- formal_math MDRT ---"
git diff --name-only --diff-filter=MDRT "$VERIFIED_BASE" "$NEW_BASE" -- formal_math
echo "exit=$?"
echo "--- formal_math all (for observation) ---"
git diff --name-status "$VERIFIED_BASE" "$NEW_BASE" -- formal_math

echo ""
echo "=== ITEM 6: HUMAN-CONFIRM PATHS ==="
python3 -I - <<'PY'
import re, subprocess, sys

verified_base = "a7d34a231e55075ebb8886ba50d5214f4a81d9f2"
new_base = "1603cfa04e30afed960cab17f53e6468de7b2b9e"
new_head = "0982cd2b9fbba2175969222a6e086581dfef2d5e"

trading_patterns = [
    r'^rust/src/bin/(x_|e_|b_|production_)[^/]*session[^/]*\.rs$',
    r'^rust/src/(economic_session|trading|funding_record)/',
    r'^rust/src/funding_record\.rs$',
    r'^trading_system/(live|execution)/',
    r'^trading_system/config/broker_config\.py$',
    r'^src/newchan/trading/',
    r'^tws_margin_check\.py$',
    r'^analysis/buy_28316_warrant\.py$',
]
secret_patterns = [
    r'\.(pem|key|p12|pfx|p8)$',
    r'(^|/)\.env(\.[^/]*)?$',
    r'(^|/)\.(envrc|netrc|npmrc|pypirc)$',
    r'(^|/)id_(rsa|ed25519|ecdsa|dsa)$',
    r'(^|/)(secrets?|credentials?)\.(json|ya?ml|toml|ini)$',
]

def list_paths(a, b):
    out = subprocess.check_output(
        ["git", "diff", "--name-only", "-z", "--no-renames", a, b]
    )
    return [p.decode("utf-8", "surrogateescape") for p in out.split(b"\0") if p]

for label, a, b in [("verified_base..new_base", verified_base, new_base), ("new_base..new_head", new_base, new_head)]:
    paths = list_paths(a, b)
    print(f"[{label}] count={len(paths)}")
    hits = []
    for p in paths:
        for pat in trading_patterns:
            if re.search(pat, p):
                hits.append(("trading", pat, p))
        for pat in secret_patterns:
            if re.search(pat, p, re.IGNORECASE):
                hits.append(("secret", pat, p))
    print(f"[{label}] hits={hits}")
    for p in paths:
        print(f"  {p}")
PY
echo "item6 python exit=$?"
