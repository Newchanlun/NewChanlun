#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
sed '/^end FM33.SegMin$/,$d' NEW4/ChanExplore/SegMin.lean >build/StrictBase.lean
cat drafts/StrictExtension.txt >>build/StrictBase.lean
python3 drafts/strict-transfer.py >>build/StrictBase.lean
echo 'end FM33.SegMin' >>build/StrictBase.lean
./run.sh lake env lean -DwarningAsError=true ../build/StrictBase.lean
