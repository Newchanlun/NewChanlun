#!/bin/bash
source "$(dirname "$0")/env.sh"
python3 "$TASK/compile.py" Chan.Proofs.PenInvariantsUniqueness Chan.Proofs.SymmetryBasics Chan.Proofs.OrderIntervals
lean "$TASK/Existing.lean"
