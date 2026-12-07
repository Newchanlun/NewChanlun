#!/bin/bash
set -eu
cd "$(dirname "$0")"
p=/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages
cp -cpR "$p" "$PWD/packages"
orb python3 -I "$PWD/checkout/formal_math/verification/runner/run.py" --repo "$PWD/checkout" --base acd29594bf85431ada5fe198b5e261c01bff5556 --head 3127c854a601c4438679fd057cb1cb03290ca5a6 --branch decl/ledger-closeout-a --workdir /tmp/fm-pre-verify-2574-r3-private --packages "$PWD/packages"
