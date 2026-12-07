set -eu
D=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2553-r3
W=$(mktemp -d /tmp/fm2553r3.XXXXXX)
trap 'chmod -R u+w "$W"; rm -rf "$W"' EXIT
env -i HOME="$HOME" ELAN_HOME="$HOME/.elan" PATH=/usr/bin:/bin /usr/bin/python3 -I "$D/build/runner.py" --repo "$D/build/repo" --base 6657f4e17aa4f9849019fa9c1c6524e2a06dc0f4 --head 3348f1a72c4fa66af4e67308cf56d9f8716158c8 --branch decl/2323-ledger-quotes --workdir "$W" --packages /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages
