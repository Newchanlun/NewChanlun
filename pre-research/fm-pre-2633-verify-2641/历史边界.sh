#!/bin/bash
set -e -o pipefail
root=/var/tmp/fm-pre-2633-verify-2641
cd "$root/repo"
export LEAN_NUM_THREADS=4 MATHLIB_NO_CACHE_ON_UPDATE=1 FM_TMPDIR="$root/tmp"
source scripts/fm_env.sh
exec > >(tee "$root/logs/06-history-enough.log") 2>&1
test "$(git rev-parse HEAD)" = 4775b43c6a3d959a37edfd8227a5abe0145fecbb
test "$(git rev-parse --is-shallow-repository)" = false
old=37cb70ab3d02c490e6c244e5d694de530c5bad6b
printf '%s\n' "$old" > "$root/oldest-boundary"
export GIT_SHALLOW_FILE="$root/oldest-boundary"
printf 'Git 进程可见的浅边界：%s\n' "$old"
git rev-parse --is-shallow-repository
git merge-base --is-ancestor "$old" HEAD
echo "判定台账基线是 HEAD 祖先：退出码 $?"
git rev-list --parents -1 "$old"
cp formal_lab/ledger.jsonl "$root/ledger-before-context"
python3 -I formal_lab/tools/lab.py admit --check
echo "admit --check 退出码 $?"
cmp formal_lab/ledger.jsonl "$root/ledger-before-context"
echo "台账逐字节比对退出码 $?"

