# Source from a script next to this file. Convert caller-relative lake paths before cd.
set -euo pipefail
root=${0:A:h}
lean=${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean}
inherited=${PROJECT_LEAN_PATH:-${LEAN_PATH:-}}
paths=()
if [[ -n $inherited ]]; then
  for p in "${(@s.:.)inherited}"; do [[ -n $p ]] && paths+=("${p:A}"); done
else
  # Machine-local fast lane. The distributed archive uses the caller's built project.
  shared=/Volumes/AgentStorage/fm-2753-r2/review-fin-call-replication-port.MFgFAS/src
  [[ -f "$root/local-cache/ChanLab/Proved/Fin/Xidx/TwoCenters.olean" ]] || {
    print -u2 '请在指定版本已构建的 formal_lab 里执行 lake env /绝对路径/replay.zsh，或设置 PROJECT_LEAN_PATH。'; exit 2; }
  paths=("$root/local-cache" "$shared/formal_math/.lake/build/lib/lean"
    "$shared"/formal_math/.lake/packages/*/.lake/build/lib/lean(N))
fi
cd "$root"
export LEAN_PATH="$root/build:${(j.:.)paths}"
