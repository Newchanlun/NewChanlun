#!/bin/bash
set -eu
p=/Volumes/AgentStorage/fm/tmp/verify-2600-r5-packages
a=/var/tmp/verify-2600-r5-ram/gate-$N/audited
tc=/home/silencehan/.elan/toolchains/leanprover--lean4---v4.36.0
test "$(realpath "$p/mathlib")" = "$p/mathlib"
cmd=(bwrap --unshare-all --die-with-parent --new-session --ro-bind /usr /usr
    --symlink usr/lib /lib --symlink usr/bin /bin --dev /dev --proc /proc --tmpfs /tmp
    --ro-bind "$tc" /lean --ro-bind "$a" /work --bind "$a/.lake" /work/.lake
    --ro-bind "$p" /work/.lake/packages --clearenv --setenv HOME /tmp
    --setenv PATH /lean/bin:/usr/bin:/bin --setenv LEAN_NUM_THREADS 4 --chdir /work /lean/bin/lake)
targets=(Chan.Proofs.OrderIntervals Chan.Proofs.HistoryBasics Chan.Proofs.SymmetryBasics
    Chan.Proofs.CutChainBasics ChanTest.OrderIntervalsWitnesses)
"${cmd[@]}" --no-build build --wfail "${targets[@]}"
"${cmd[@]}" build --wfail "${targets[@]}"
