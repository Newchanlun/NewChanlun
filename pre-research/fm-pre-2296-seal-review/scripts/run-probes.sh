#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 scripts/old-types.py >logs/旧核类型.txt 2>&1 &
a=$!
bash scripts/lean.sh scripts/Probe.lean >logs/内核原始.txt 2>&1 &
b=$!
bash scripts/lean.sh scripts/Contracts.lean >logs/合同例.txt 2>&1 &
c=$!
result=0
for pair in "$a:旧环境" "$b:现环境" "$c:合同例"; do
 if wait "${pair%:*}";then echo "${pair#*:} 0";else code=$?; echo "${pair#*:} $code";result=1;fi
done
exit "$result"
