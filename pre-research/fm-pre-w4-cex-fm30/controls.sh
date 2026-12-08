#!/bin/bash
source "$(dirname "$0")/env.sh"
python3 "$TASK/compile.py" ChanTest.Fm10dBaseRegressions ChanExplore.Examples ChanTest.PenBridge
lean "$TASK/Controls.lean"
