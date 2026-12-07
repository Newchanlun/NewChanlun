set -eu
D=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2617-r1
cd /Volumes/AgentStorage/fm/work/verify-2617-r1/formal_math
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=4 TMPDIR="$D/tmp"
lake env lean "$D/$1.lean" > "$D/$1.log" 2>&1

