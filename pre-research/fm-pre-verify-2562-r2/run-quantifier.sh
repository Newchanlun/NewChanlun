set -eu
D=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2562-r2
cd "$D/target/formal_math"
P=/Volumes/AgentStorage/fm/tmp/fm-pre-2560-pen/build/olean
for d in /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages/*/.lake/build/lib/lean; do P="$P:$d"; done
LEAN_PATH="$P" ~/.elan/bin/lean "$D/量词核对.lean"
