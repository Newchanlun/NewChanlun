#!/usr/bin/env bash
set -eo pipefail
root=/var/tmp/fm-pre-2633-verify-2641-r2
log=/Volumes/AgentStorage/fm/tmp/fm-pre-2633-verify-2641-r2
cd "$root/repo"
export LEAN_NUM_THREADS=4 MATHLIB_NO_CACHE_ON_UPDATE=1 FM_TMPDIR="$root/tmp"
source scripts/fm_env.sh
test "$(git rev-parse HEAD)" = c22fc9818889658f915c516ffd6623e785571455
base=37cb70ab3d02c490e6c244e5d694de530c5bad6b
test "$(git rev-parse --is-shallow-repository)" = false
printf '%s\n' "$base" > "$root/boundary"
export GIT_SHALLOW_FILE="$root/boundary"
check() {
    mode=$1
    rc=0
    shallow=$(git rev-parse --is-shallow-repository)
    git merge-base --is-ancestor "$base" HEAD || rc=$?
    printf '%s: shallow=%s, merge-base --is-ancestor=%s\n' "$mode" "$shallow" "$rc"
    test "$shallow:$rc" = "$2:$3"
    rc=0
    python3 -I formal_lab/tools/lab.py admit --check > "$log/$mode.log" 2>&1 || rc=$?
    printf '%s: admit --check=%s\n' "$mode" "$rc"
    tail -1 "$log/$mode.log"
    test "$rc" = "$4"
    if test "$rc" = 0; then
        test "$(tail -1 "$log/$mode.log")" = 'LAB GREEN OK 69'
    fi
}
git rev-list --parents -1 "$base"
check reachable true 0 0
git rev-parse HEAD > "$root/boundary"
git rev-list --parents -1 HEAD
check cut true 1 1
python3 -I - "$log/cut.log" "$base" <<'PY'
from collections import Counter
import json, re, sys
from pathlib import Path
rows = [json.loads(line) for line in Path("formal_lab/ledger.jsonl").read_text().splitlines()]
expected = Counter(row["name"] for row in rows if row["base_commit"] == sys.argv[2])
lines = Path(sys.argv[1]).read_text().splitlines()
rx = re.compile(r"LAB RED LEDGER_COMPUTED (\S+) 现算字段不一致：base_commit")
actual = Counter(m[1] for line in lines if (m := rx.fullmatch(line)))
assert len(rows) == len(lines) == len(expected) == 69 and actual == expected
print("69 条基线均被截断，报错按条目名与台账一一对应。")
PY
unset GIT_SHALLOW_FILE
check restored false 0 0
