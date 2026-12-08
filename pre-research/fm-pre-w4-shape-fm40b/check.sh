#!/bin/bash
set -eu
root=/var/tmp/fm-pre-w4-shape-fm40b
cd "$root"
# vmlean 读取金源后回到本任务的模块根，避免向基线源码树写入产物。
if [ "${1:-}" = "inner" ]; then
  lean -o Fm40bStmts.olean Fm40bStmts.lean > statements.log 2>&1
  lean -o Fm40bWitnesses.olean Fm40bWitnesses.lean > witnesses.log 2>&1
  bash replay-symbolic.sh > symbolic.log 2>&1
  exit
fi
bash vmlean.sh bash "$root/check.sh" inner
