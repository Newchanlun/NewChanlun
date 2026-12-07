set -eu
D=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2561-r2
R=$D/build/repo
W=$(mktemp -d /tmp/fm2561.XXXXXX)
printf '%s\n' "$W" > "$D/build/workdir"
env -i HOME="$HOME" ELAN_HOME="$HOME/.elan" PATH=/usr/bin:/bin /usr/bin/python3 -I "$R/formal_math/verification/runner/run.py" --repo "$R" --base 74f4d38f7e3ded7075ea71effb9f2c0ef46e5e47 --head 4729cbf76845e9ab42fab53fd5633a8c4fe26dc7 --branch audit/2558-literal-refutations --workdir "$W" --packages /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages
