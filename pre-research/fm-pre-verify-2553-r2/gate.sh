set -eu
D=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2553-r2
W=$(mktemp -d /tmp/fm2553r2.XXXXXX)
trap 'chmod -R u+w "$W"; rm -rf "$W"' EXIT
env -i HOME="$HOME" ELAN_HOME="$HOME/.elan" PATH=/usr/bin:/bin /usr/bin/python3 -I "$D/build/runner.py" --repo "$D/build/repo" --base f6012b17cb9b1f208b95c1fd444daa80a5776e47 --head b5fdf4871c0e06c03de6890259dd78ee60960078 --branch decl/2323-ledger-quotes --workdir "$W" --packages /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages
