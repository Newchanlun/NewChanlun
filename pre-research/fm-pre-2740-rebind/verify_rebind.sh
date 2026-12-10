#!/usr/bin/env bash
set -euo pipefail

export GIT_PAGER=cat
REPO_DIR="/var/tmp/fm-pre-2740-rebind/repo"
cd "$REPO_DIR"

VERIFIED_BASE="be33c71054fd4473c18ef4f9968ebc760bcebbd5"
VERIFIED_HEAD="60e2dfa8f8f14c85a213a10c1d3ae33e28334ec0"
NEW_BASE="e02dc5471b0c007ff81702f443f86fb82cfa2491"
NEW_HEAD="d571fc969c894a7ecd01ce6763909cf991d48a99"
EXPECTED_PATCH_ID="413a58f1764d838837c11c73382620733235eb86"
EXPECTED_2728="1dc6713610aad0afd611dc88a90defd18c2372b2"

echo "=== [1] 谱系核验 ==="
check_anc() {
  local a="$1" b="$2" label="$3"
  if git --no-pager merge-base --is-ancestor "$a" "$b"; then
    echo "OK: $label ($a -> $b) rc=0"
  else
    echo "FAIL: $label ($a -> $b) rc=$?"
  fi
}

check_anc "$VERIFIED_BASE" "$VERIFIED_HEAD" "verified_base..verified_head"
check_anc "$VERIFIED_HEAD" "$NEW_HEAD" "verified_head..new_head"
check_anc "$NEW_BASE" "$NEW_HEAD" "new_base..new_head"
check_anc "$VERIFIED_BASE" "$NEW_BASE" "verified_base..new_base"

REMOTE_MAIN=$(git --no-pager ls-remote origin refs/heads/main | awk '{print $1}')
echo "remote origin/main = $REMOTE_MAIN"
if [ "$NEW_BASE" = "$REMOTE_MAIN" ]; then
  echo "INFO: new_base == remote_main"
else
  echo "INFO: remote_main advanced beyond new_base, fetching remote_main for ancestor check"
  git --no-pager fetch origin "$REMOTE_MAIN"
fi
check_anc "$NEW_BASE" "$REMOTE_MAIN" "new_base..remote_main"

echo ""
echo "=== [2] PR 字节恒等与 patch-id ==="
RAW_OLD="/var/tmp/fm-pre-2740-rebind/raw_old.txt"
RAW_NEW="/var/tmp/fm-pre-2740-rebind/raw_new.txt"
git --no-pager diff --raw --no-renames --no-abbrev "$VERIFIED_BASE" "$VERIFIED_HEAD" > "$RAW_OLD"
git --no-pager diff --raw --no-renames --no-abbrev "$NEW_BASE" "$NEW_HEAD" > "$RAW_NEW"

echo "--- raw_new ---"
cat "$RAW_NEW"
if cmp -s "$RAW_OLD" "$RAW_NEW"; then
  echo "OK: raw diff byte-identical"
else
  echo "FAIL: raw diff differs"
  diff -u "$RAW_OLD" "$RAW_NEW" || true
fi

ACTUAL_PATCH_ID=$(git --no-pager diff "$NEW_BASE" "$NEW_HEAD" | git --no-pager patch-id --stable | awk '{print $1}')
echo "actual_patch_id   = $ACTUAL_PATCH_ID"
echo "expected_patch_id = $EXPECTED_PATCH_ID"
if [ "$ACTUAL_PATCH_ID" = "$EXPECTED_PATCH_ID" ]; then
  echo "OK: patch-id matches"
else
  echo "FAIL: patch-id mismatch"
fi

echo ""
echo "=== [3] 追平引入改动范围 ==="
FORBIDDEN_PATHS=$(git --no-pager diff --name-only "$VERIFIED_BASE" "$NEW_BASE" -- formal_math scripts .github/workflows/formal-lab.yml .github/workflows/formal-math.yml)
if [ -z "$FORBIDDEN_PATHS" ]; then
  echo "OK: formal_math/scripts/formal-lab.yml/formal-math.yml diff is empty"
else
  echo "FAIL: unexpected changes in protected paths:"
  echo "$FORBIDDEN_PATHS"
fi

LAB_COMMITS=$(git --no-pager log --format=%H "$VERIFIED_BASE..$NEW_BASE" -- formal_lab)
echo "formal_lab commits in verified_base..new_base:"
echo "$LAB_COMMITS"
if [ "$LAB_COMMITS" = "$EXPECTED_2728" ]; then
  echo "OK: formal_lab commits exactly match #2728 ($EXPECTED_2728)"
else
  echo "FAIL: formal_lab commits do not exactly match $EXPECTED_2728"
fi

LAB_TOOLS_DIFF=$(git --no-pager diff --name-only "$VERIFIED_BASE" "$NEW_BASE" -- formal_lab/tools formal_lab/README.md)
if [ -z "$LAB_TOOLS_DIFF" ]; then
  echo "OK: formal_lab/tools and formal_lab/README.md diff is empty"
else
  echo "FAIL: unexpected changes in formal_lab/tools or formal_lab/README.md:"
  echo "$LAB_TOOLS_DIFF"
fi

echo ""
echo "=== [4] 台账核验 ==="
LEDGER_DIFF=$(git --no-pager diff "$NEW_BASE" "$NEW_HEAD" -- formal_lab/ledger.jsonl)
if [ -z "$LEDGER_DIFF" ]; then
  echo "OK: formal_lab/ledger.jsonl diff is empty in new_base..new_head"
else
  echo "FAIL: formal_lab/ledger.jsonl changed in new_base..new_head"
fi

echo ""
echo "=== [6] 人工确认路径核验 ==="
ALL_PATHS="/var/tmp/fm-pre-2740-rebind/all_paths.txt"
{
  git --no-pager diff --name-only --no-renames "$VERIFIED_BASE" "$NEW_BASE"
  git --no-pager diff --name-only --no-renames "$NEW_BASE" "$NEW_HEAD"
} | sort -u > "$ALL_PATHS"

echo "total unique paths in (verified_base..new_base) U (new_base..new_head): $(wc -l < "$ALL_PATHS")"
cat "$ALL_PATHS"

python3 - "$ALL_PATHS" <<'PYEOF'
import re, sys

paths = [line.strip() for line in open(sys.argv[1], encoding="utf-8") if line.strip()]

live_patterns = [
    r"^rust/src/bin/(x_|e_|b_|production_)[^/]*session[^/]*\.rs$",
    r"^rust/src/(economic_session|trading|funding_record)/",
    r"^rust/src/funding_record\.rs$",
    r"^trading_system/(live|execution)/",
    r"^trading_system/config/broker_config\.py$",
    r"^src/newchan/trading/",
    r"^tws_margin_check\.py$",
    r"^analysis/buy_28316_warrant\.py$",
]

secret_patterns = [
    r"\.(pem|key|p12|pfx|p8)$",
    r"(^|/)\.env(\.[^/]*)?$",
    r"(^|/)\.(envrc|netrc|npmrc|pypirc)$",
    r"(^|/)id_(rsa|ed25519|ecdsa|dsa)$",
    r"(^|/)(secrets?|credentials?)\.(json|ya?ml|toml|ini)$",
]

hits = []
for p in paths:
    for pat in live_patterns:
        if re.search(pat, p):
            hits.append(("实盘下单与资金", p, pat))
    for pat in secret_patterns:
        if re.search(pat, p, re.IGNORECASE):
            hits.append(("密钥与凭证", p, pat))

if hits:
    print("FAIL: high-risk path hits:")
    for cat, p, pat in hits:
        print(f"  [{cat}] {p} (matched {pat})")
    sys.exit(1)
else:
    print("OK: zero hits on 实盘下单与资金 / 密钥与凭证")
PYEOF
