#!/bin/zsh
set -eu
cd "${0:A:h}"
mkdir -p lib
./use.zsh --version
./use.zsh -R upstream -o lib/SecondPointCandidatesDefs.olean upstream/SecondPointCandidatesDefs.lean
for m in Policies Bounds Candidate NewCenter PriceWindows Cash; do
  echo "编译 $m"
  ./use.zsh -o "lib/$m.olean" "$m.lean"
done
./use.zsh Proofs.lean
