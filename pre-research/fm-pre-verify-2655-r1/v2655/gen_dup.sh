#!/bin/bash
# 生成重复陈述检查文件：导入 Chan 与 ChanTest 全部模块
R=/var/tmp/fm-pre-verify-2655-r1/repo/formal_math
O=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2655-r1/v2655/DupCheck.lean
cd $R || exit 1
{
  echo "import Lean"
  find Chan ChanTest -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | sort | sed 's/^/import /'
  cat /Volumes/AgentStorage/fm/tmp/fm-pre-verify-2655-r1/v2655/DupBody.lean
} > $O
grep -c '^import' $O
