#!/bin/bash
source "$(dirname "$0")/env.sh"
python3 "$TASK/compile.py" Chan.Defs.Base.Kline Chan.Proofs.PenInvariantsDual Chan.Proofs.PenStateMachine
