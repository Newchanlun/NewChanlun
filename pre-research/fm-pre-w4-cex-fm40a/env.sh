export ROOT=/var/tmp/fm40a.dRYG5M9B
export TASK=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm40a
cd "$ROOT/formal_math"
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_PATH="$ROOT/oleans"
for pkg in "$PWD"/.lake/packages/*; do
  export LEAN_PATH="$LEAN_PATH:$pkg/.lake/build/lib/lean"
done

