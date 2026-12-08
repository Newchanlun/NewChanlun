#!/bin/bash
set -eu
source "$(dirname "$0")/env.sh"
python3 "$TASK/local_build.py" ChanTest.Closeout2322Regressions
lean "$TASK/CheckRegression.lean" > "$TASK/主干回归.log"

