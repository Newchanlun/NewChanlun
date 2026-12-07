#!/bin/sh
orb python3 -I "$PWD/run.py" --repo "$PWD/checkout" --base d1e9d5a95b9ed5317a2efa902717d828219fe81b --head 4af5f9bc8875bb7e0dc8f9c447bec8937797ba88 --branch proof/2557-closeout-regressions --workdir /tmp/fm-pre-verify-2563-r3-final --packages /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages >闸门.log 2>&1
echo $? > 闸门退出.txt
