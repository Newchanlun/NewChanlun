#!/bin/bash
set -euo pipefail
r=/Volumes/AgentStorage/fm/work/verify-2607-r1
t=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2607-r1
p=$r-packages
q=/tmp/fm-pre-verify-2607-r1/target
h=31444e8cde4f5d4ffff422545ee134df4a89469e
v=/home/silencehan/.elan/toolchains/leanprover--lean4---v4.36.0
mkdir -m 700 "$q"
git -C "$r" archive "$h" -- formal_math/Chan formal_math/Chan.lean formal_math/ChanTest formal_math/ChanChallenge formal_math/ChanDyn formal_math/ChanExplore formal_math/ChanExplore.lean formal_math/lakefile.toml formal_math/lake-manifest.json formal_math/lean-toolchain | tar -xf - -C "$q"
mkdir -p "$q/formal_math/.lake/packages"
args=(--unshare-all --die-with-parent --new-session --clearenv --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/lib /lib --dev /dev --proc /proc --tmpfs /tmp --dir /home/check --setenv HOME /home/check --setenv PATH /tool/bin:/usr/bin:/bin --setenv LEAN_NUM_THREADS 4 --ro-bind "$v" /tool --ro-bind "$q/formal_math" /project --bind "$q/formal_math/.lake" /project/.lake --ro-bind "$p" /project/.lake/packages --ro-bind "$t/Names.lean" /Names.lean --chdir /project)
bwrap "${args[@]}" lake build --wfail Chan.Defs.Signal.Rhythm
printf '模块构建退出 0\n'
bwrap "${args[@]}" lake env lean /Names.lean
printf '七项 #check 退出 0\n'
