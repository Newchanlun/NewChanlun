set -eu
D=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2562-r5
R=$D/build/target
W=$(mktemp -d /tmp/fm2562r5.XXXXXX)
trap 'chmod -R u+w "$W" && rm -rf -- "$W"' EXIT
env -i HOME="$HOME" ELAN_HOME="$HOME/.elan" PATH=/usr/bin:/bin /usr/bin/python3 -I "$D/build/formal_math/verification/runner/run.py" --repo "$R" --base 1a765c458489c366b772d5b1552de339d6bfac28 --head ee01f41dac91faf269e5876be5910407d9d3b127 --branch decl/2559-freeze-notes-quotes --workdir "$W" --packages /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages
