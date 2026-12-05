#!/bin/bash
set -eu
cd "$(dirname "$0")/../NEW4"
cache=/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages
mkdir -p .lake
[ -L .lake/packages ] || ln -s "$cache" .lake/packages
export LEAN_NUM_THREADS=2
exec sandbox-exec -p "(version 1)(allow default)(deny file-write* (subpath \"$cache\"))" "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lake" --fail-fast --wfail build
