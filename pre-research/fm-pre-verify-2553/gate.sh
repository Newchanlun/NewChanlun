set -eu
D=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2553
cd "$D"
W=$(mktemp -d /tmp/fm2553.XXXXXX)
echo "$W" > gate.work
trap 'chmod -R u+w "$W" && rm -rf "$W"' EXIT
env -i HOME="$HOME" ELAN_HOME="$HOME/.elan" PATH=/usr/bin:/bin /usr/bin/python3 -I "$D/trusted.py" --repo "$D/repo" --base f6012b17cb9b1f208b95c1fd444daa80a5776e47 --head 95f4a96454a04a70dfd2098263536bb14dac1d21 --branch decl/2323-ledger-quotes --workdir "$W" --packages /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages
