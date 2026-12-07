set -eu
D=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2562-r4
R=$D/build/target
W=$(mktemp -d /tmp/fm2562r4.XXXXXX)
trap 'chmod -R u+w "$W" && rm -rf -- "$W"' EXIT
env -i HOME="$HOME" ELAN_HOME="$HOME/.elan" PATH=/usr/bin:/bin /usr/bin/python3 -I "$D/build/formal_math/verification/runner/run.py" --repo "$R" --base e2c930163327be640e7062ac6d1388614d3c9312 --head 470ba4ebee839f102f4d1174c5747e282d905d3e --branch decl/2559-freeze-notes-quotes --workdir "$W" --packages /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages
