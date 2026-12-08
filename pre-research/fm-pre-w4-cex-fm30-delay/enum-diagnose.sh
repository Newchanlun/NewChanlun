#!/bin/bash
set -euo pipefail
art=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm30-delay
cd /var/tmp/fm-pre-w4-cex-fm30-delay/repo/formal_math
sed '/^#eval/,$d' "$art/Enumerate.lean" > EnumDiagnose.lean
cat >> EnumDiagnose.lean <<'LEAN'
#print axioms bars
#print axioms histories
#print axioms rangeRead
#print axioms spanRead
#print axioms scan
#print scan
#synth Inhabited Scan
LEAN
exec bash "$art/run.sh" EnumDiagnose.lean
