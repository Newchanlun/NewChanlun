#!/bin/bash
set -eu
cd "$(dirname "$0")"
cd checkout
git log --format='%H %P %s' ffa1f20..7e2a35d
git show -s --format='%H %P' 3406b53 ba4eb31
git diff --numstat ba4eb31 3406b53
git diff --numstat 7e2a35d HEAD
for b in Chan/Proofs/PenInvariantsBase Chan/Proofs/PenInvariantsOldDecomp Chan/Proofs/PenSublist Chan/Proofs/PenBridge Chan/Proofs/PenInvariantsDecomp Chan/Proofs/PenInvariantsBudget; do
 echo "$b"
 grep -nE '^(private )?(abbrev EdgeRel|(theorem (option_all_eq_true_iff|head_rel_of_isChain_cons|isChain_tail_of_cons|isChain_cons_of_head|isChain_append_singleton|sublist_of_pairwise|inv1_choicesSaturated|penPivots_choicesSaturated)))' "formal_math/$b.lean"
done
