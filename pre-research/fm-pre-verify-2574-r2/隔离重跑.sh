#!/bin/bash
set -eu
cd "$(dirname "$0")"
p=/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages
cp -cpR "$p" "$PWD/packages"
orb python3 -I "$PWD/checkout/formal_math/verification/runner/run.py" --repo "$PWD/checkout" --base b29b1f92c761b6b19f1f810e37f245396ed0459d --head ad715a3d36c0d04a5899b658a9c1537e0d40da26 --branch decl/ledger-closeout-a --workdir /tmp/fm-pre-verify-2574-r2-private --packages "$PWD/packages"
