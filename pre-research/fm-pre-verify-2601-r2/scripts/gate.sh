#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
W="$(pwd)"; V=/var/tmp/fm-pre-verify-2601-r2
orb mkdir -m 700 "$V"
orb findmnt -n -T "$V" -o TARGET,FSTYPE >logs/fs.txt
COPYFILE_DISABLE=1 tar -C /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112 -cf - packages | orb tar -xf - -C "$V"
set +e
orb python3 -I "$W/src/formal_math/verification/runner/run.py" --repo "$W/src" --base 5a6ab76810cb223acaecc37c12d44b7bb241a74c --head 07bb4f3625bdc26ca203907bee1cf10d6601a79a --branch decl/2296-register-open-choices --workdir "$V/gate" --packages "$V/packages" > logs/gate.log 2>&1
r=$?; echo "$r" > logs/gate_exit.txt; exit "$r"
