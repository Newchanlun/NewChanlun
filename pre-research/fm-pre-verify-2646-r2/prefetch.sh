#!/bin/bash
set -eu
for c in HEAD dbb91e0d e956ca00 b28c21a6 396e3232; do
 git ls-tree "$c:formal_math" -- HISTORY.md formalization.yaml | awk '{print $3}'
done | sort -u > ../ledger-blobs
git -c fetch.negotiationAlgorithm=noop fetch --no-tags --no-write-fetch-head origin --stdin < ../ledger-blobs
