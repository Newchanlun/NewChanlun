#!/bin/bash
set -eo pipefail
task=/var/tmp/fm-pre-w4-cex-supp-20-40a
out=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-supp-20-40a
for f in Fm20SuppStmts Fm40aSuppStmts Fm40aSuppWitnesses; do
  bash "$out/lean_review.sh" "$task/$f.lean"
  printf '通过：%s\n' "$f"
done
cat "$task/Fm40aSuppWitnesses.lean" > "$task/WitnessAudit.lean"
printf '\n#print axioms ChanTest.ProxyKernelWitnesses.fine_macd_hist_separates\n#print axioms ChanTest.ProxyKernelWitnesses.price_red_sum_vs_signed_sum_opposite\n' >> "$task/WitnessAudit.lean"
bash "$out/lean_review.sh" "$task/WitnessAudit.lean"
