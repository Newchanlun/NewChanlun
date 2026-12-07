set -eu
D=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2561
W=$(cat "$D/build/workdir")
T="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"
P=/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages
export LEAN_PATH="$W/audited/.lake/build/lib/lean"
for L in "$P"/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$L"; done
cd "$D"
"$T/bin/lean" Axioms.lean > axioms.log
"$T/bin/lean" Supplement.lean > supplement.log
