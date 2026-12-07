#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
for pair in 2320:7471139765 2321:7471164849 2322:7471106708 2323:7468913453 2555:7470586337 2556:7469708900; do
 gh api "repos/Newchanlun/NewChanlun/issues/comments/${pair#*:}" --jq .body > "logs/${pair%:*}-结论.md"
done
