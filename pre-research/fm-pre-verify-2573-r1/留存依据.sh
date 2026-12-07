#!/bin/bash
set -eu
cd "$(dirname "$0")"
m=/Volumes/AgentStorage/fm/tmp/pre-research-mirror-git
s=bbddb18a4a80d53e54a9e33b5cffa7fccd1fe208
for f in audit_checks.py check_numbers.log; do git -C "$m" show "$s:pre-research/fm-pre-2558-audit/$f" > "作者_$f"; done
b=f192d08f45fc00d69d4cbb04eac1d1c298883cb1
git -C checkout show "$b:formal_math/Chan/Audit/Math/MainlinePenRefutations.lean" > 受审模块.lean
