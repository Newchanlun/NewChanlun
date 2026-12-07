#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
W="$(pwd)"; V=/var/tmp/fm-pre-verify-2601-r1
set +e
orb python3 -I "$W/src/formal_math/verification/runner/run.py" --repo "$W/src" --base cf482eae3b411769f6e7de4813453fdbf59e94ec --head 6b19dd4d8bb432b02abfa7053a1b18d7db622b29 --branch decl/2296-register-open-choices --workdir "$V/verified" --packages "$V/packages" > logs/gate.log 2>&1
r=$?; echo "$r" > logs/gate_exit.txt; exit "$r"
