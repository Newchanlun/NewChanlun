set -eu
pk=/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages
export LEAN_PATH="$PWD/local-build":$(printf '%s:' "$pk"/*/.lake/build/lib/lean)
"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" probes.lean
