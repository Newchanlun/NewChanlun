#!/bin/bash
set -eu -o pipefail
root=/var/tmp/fm-pre-2633-verify-2641
cd "$root/repo"
export LEAN_NUM_THREADS=4 MATHLIB_NO_CACHE_ON_UPDATE=1 FM_TMPDIR="$root/tmp"
source scripts/fm_env.sh
exec > >(tee "$root/logs/03-single-line.log") 2>&1
head=4775b43c6a3d959a37edfd8227a5abe0145fecbb
base=6077b25898ea3c35859929537bc75219837f418e
for side in head base; do
  git checkout -q --detach "${!side}"
  printf '%s\n' "验收：单行历史推进。" >> formal_math/HISTORY.md
  git add -- formal_math/HISTORY.md
  git -c user.name=独立验收 -c user.email=verifier@example.invalid -c commit.gpgSign=false commit -qm "验收：$side 单行推进"
  git rev-parse HEAD
  changes=$(git diff --numstat HEAD^ HEAD)
  printf '%s\n' "$changes"
  test "$changes" = $'1\t0\tformal_math/HISTORY.md'
  cp formal_lab/ledger.jsonl "$root/ledger-before-single-line"
  rc=0
  python3 -I formal_lab/tools/lab.py admit --check > "$root/logs/03-one-$side.log" || rc=$?
  echo "$side: admit --check 退出码 $rc"
  tail -1 "$root/logs/03-one-$side.log"
  cmp "$root/ledger-before-single-line" formal_lab/ledger.jsonl
  echo "台账逐字节比对退出码 $?"
done
git checkout -q --detach "$head"

