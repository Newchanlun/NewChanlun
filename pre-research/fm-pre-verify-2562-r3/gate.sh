set -eu
D=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2562-r3
R=$D/target
W=$(mktemp -d /tmp/fm2562r3.XXXXXX)
trap 'chmod -R u+w "$W" && rm -rf -- "$W"' EXIT
env -i HOME="$HOME" ELAN_HOME="$HOME/.elan" PATH=/usr/bin:/bin /usr/bin/python3 -I "$R/formal_math/verification/runner/run.py" --repo "$R" --base c2b2586c5504c5f022fa0bc1ef8d35e4e87c0ca6 --head 33c5c793516c7a9385dc676299e1676e0d8e017f --branch decl/2559-freeze-notes-quotes --workdir "$W" --packages /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages
