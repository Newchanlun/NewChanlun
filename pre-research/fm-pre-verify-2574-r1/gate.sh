#!/bin/bash
set -eu
cd "$(dirname "$0")"
b=5231e791b9d0a748838fde20c330745b259206b4
h=a63ec84e2f90bb7628bf4bc31574f461cf1c9feb
git -C checkout archive "$b" formal_math > /dev/null
orb python3 -I "$PWD/checkout/formal_math/verification/runner/run.py" --repo "$PWD/checkout" --base "$b" --head "$h" --branch decl/ledger-closeout-a --workdir /tmp/fm-pre-verify-2574-r1 --packages /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages
