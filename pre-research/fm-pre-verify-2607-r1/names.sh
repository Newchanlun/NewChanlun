#!/bin/bash
set -euo pipefail
p=/Volumes/AgentStorage/fm/work/verify-2607-r1-packages
v=/home/silencehan/.elan/toolchains/leanprover--lean4---v4.36.0
g=/tmp/fm-pre-verify-2607-r1/gate-1/audited/.lake/build/lib/lean
test -r "$g/Chan/Defs/Base/Fractal.olean"
test -r "$g/Chan/Defs/Signal/Rhythm.olean"
lp=/built
for x in "$p"/*/.lake/build/lib/lean; do lp="$lp:/pkgs/${x#"$p/"}"; done
exec bwrap --unshare-all --die-with-parent --new-session --clearenv \
 --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/lib /lib --dev /dev --proc /proc --tmpfs /tmp \
 --ro-bind "$v" /tool --ro-bind "$g" /built --ro-bind "$p" /pkgs --setenv LEAN_PATH "$lp" \
 --ro-bind /Volumes/AgentStorage/fm/tmp/fm-pre-verify-2607-r1/Names.lean /Names.lean /tool/bin/lean /Names.lean
