#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
W=$PWD; V=/var/tmp/fm-pre-verify-2606-r1
orb mkdir -m 700 "$V"
orb findmnt -T "$V" -no TARGET,FSTYPE >logs/orb-fs.txt
COPYFILE_DISABLE=1 tar -C /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112 -cf - packages | orb tar -xf - -C "$V"
set +e
orb python3 -I "$W/src/formal_math/verification/runner/run.py" --repo "$W/src" --base cbad303db76b8496c8764e51ff1494ce2008c9f9 --head c53ec011704d22115c90d7bd335afb774d189eae --branch decl/2296-second-point-scope --workdir "$V/gate" --packages "$V/packages" >logs/gate.log 2>&1
r=$?; echo "$r" >logs/gate-exit.txt; exit "$r"
