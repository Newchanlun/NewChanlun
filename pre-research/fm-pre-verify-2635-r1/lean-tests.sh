#!/bin/bash
set -eo pipefail
d=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2635-r1
export PYTHONDONTWRITEBYTECODE=1
python3 "$d/make-tests.py"
cd repo/formal_math
export FM_TMPDIR=/var/tmp/fm-pre-verify-2635-r1/tmp
source ../scripts/fm_env.sh
for f in Audit*.lean; do
  echo "$f"
  lake env lean "$f" > "$d/lean-${f%.lean}.log" || echo "失败 $f"
done
