#!/bin/zsh
set -eu
cd "${0:A:h}"
./use.zsh --version
./prepare.zsh
for mod in Read Deal Experiment Quantifier QuoteFacts; do
  print -- "编译 TO43.$mod"
  ./use.zsh -o "lib/TO43/$mod.olean" "TO43/$mod.lean"
done
./use.zsh ProofReceipt.lean
echo '编译完成'
