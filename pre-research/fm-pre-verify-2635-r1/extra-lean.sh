set -eo pipefail
d=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2635-r1
cd repo/formal_math
export FM_TMPDIR=/var/tmp/fm-pre-verify-2635-r1/tmp
source ../scripts/fm_env.sh
lake env lean "$d/$1.lean" > "$d/$1.log"
