set -eu
export FM_HOME=/var/tmp/fm-pre-w4-cex-fm30
export TASK=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm30
cd "$FM_HOME/formal_math"
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
export LEAN_PATH="$PWD/.lake/build/lib/lean"
for lib in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$lib"
done
export LEAN_PATH
