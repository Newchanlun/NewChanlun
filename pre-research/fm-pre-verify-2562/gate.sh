set -eu
D=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2562
R=$D/target
W=$(mktemp -d /tmp/fm2562.XXXXXX)
trap 'chmod -R u+w "$W" && rm -rf -- "$W"' EXIT
env -i HOME="$HOME" ELAN_HOME="$HOME/.elan" PATH=/usr/bin:/bin /usr/bin/python3 -I "$R/formal_math/verification/runner/run.py" --repo "$R" --base 74f4d38f7e3ded7075ea71effb9f2c0ef46e5e47 --head e6c5043233ea0968d46a50de9fe22a1931dcd698 --branch decl/2559-freeze-notes-quotes --workdir "$W" --packages /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages
