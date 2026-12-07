#!/bin/bash
set -eu
export N="$1"
d=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2600-r5
ram=/var/tmp/verify-2600-r5-ram
cd "$d"
grep -q '^FM RESULT GREEN' "gate$N.log"
grep -q '运行器退出 0' "serial$N.log"
mkdir -p "$ram/refs"
bash targets.sh > targets.log 2>&1
bash run-originals.sh > originals.log 2>&1
bash lean-check.sh Axioms.lean > axioms.log 2>&1
python3 read-lean.py > lean-summary.log
cat targets.log lean-summary.log

