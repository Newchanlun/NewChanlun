#!/bin/bash
set -eu
source "$(dirname "$0")/env.sh"
python3 "$TASK/local_build.py" Chan.Proxy.Macd Chan.Proxy.MaArea
lean "$TASK/Fm40aStmts.lean" > "$TASK/类型检查.log"
lean "$TASK/WitnessChecks.lean" > "$TASK/判例.log"
touch "$ROOT/ready"
python3 "$TASK/local_build.py" Chan.Proofs.DivergenceCloseout
lean "$TASK/CheckMain.lean" > "$TASK/主干声明.log"

