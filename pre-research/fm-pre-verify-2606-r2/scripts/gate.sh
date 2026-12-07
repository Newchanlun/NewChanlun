#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
W=$PWD; V=/var/tmp/fm-pre-verify-2606-r2-560ae8a6
orb mkdir -m 700 "$V"
orb findmnt -T "$V" -no TARGET,FSTYPE >logs/orb-fs.txt
COPYFILE_DISABLE=1 tar -C /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112 -cf - packages | orb tar -xf - -C "$V"
set +e
orb python3 -I "$W/src/formal_math/verification/runner/run.py" --repo "$W/src" --base 703d9e2c18c6b604016e41f6fcc149f0f4abe38e --head 560ae8a6b5d34972c20583c8ee6acbe5b12e5119 --branch decl/2296-second-point-scope --workdir "$V/gate" --packages "$V/packages" >logs/gate.log 2>&1
r=$?; echo "$r" >logs/gate-exit.txt; exit "$r"
