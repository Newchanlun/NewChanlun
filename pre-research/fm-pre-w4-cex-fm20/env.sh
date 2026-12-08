set -eu
D=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm20
cd /var/tmp/fm-pre-w4-cex-fm20/formal_math
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_PATH="$PWD/.lake/build/lib/lean"
for pkg in .lake/packages/*; do
  export LEAN_PATH="$LEAN_PATH:$PWD/$pkg/.lake/build/lib/lean"
done
