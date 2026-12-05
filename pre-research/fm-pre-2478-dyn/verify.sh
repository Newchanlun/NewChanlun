#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p logs build/ChanExplore
{
  bash ./run-lean.sh --version
  for mod in B17Cross B17Market B17Models B17Suffix; do
    echo "编译 ChanExplore/$mod.lean"
    bash ./run-lean.sh -o "build/ChanExplore/$mod.olean" "ChanExplore/$mod.lean"
    echo "通过 ChanExplore/$mod.lean"
  done
} > logs/BUILD.log 2>&1
bash ./run-lean.sh AuditAxioms.lean > logs/AXIOMS.log 2>&1
