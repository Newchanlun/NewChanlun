#!/bin/zsh
# 用冻结依赖的只读对象，在新目录中重编全部七个本件模块。
set -euo pipefail
src=${0:A:h}
: "${1:?请指定一个尚不存在的仓外输出目录}"
out=${1:A}
if [[ -z ${FM61_DEPS:-} ]]; then
  peer=/Volumes/AgentStorage/2756-phase-peer.nzfOGzp3
  source "$peer/env.zsh"
  FM61_DEPS="$peer:$peer/build:$DEPENDENCY_LEAN_PATH"
fi
lean=${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean}
mkdir "$out"
cd "$out"
export LEAN_PATH="$out:$FM61_DEPS"
{
  "$lean" --version
  for m in Track AnchorH SlotsH WaveH ReplayH ShapeH AuditH; do
    cp "$src/$m.lean" .
    print -- "+ $m"
    "$lean" -R . -j1 -M2300 -DwarningAsError=true -o "$m.olean" "$m.lean"
  done
} 2>&1 | tee "$out/kernel.log"
