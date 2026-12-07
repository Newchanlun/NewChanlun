#!/bin/bash
set -eu
root=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2600-r5
p=/Volumes/AgentStorage/fm/tmp/verify-2600-r5-packages
tc=/home/silencehan/.elan/toolchains/leanprover--lean4---v4.36.0
lp=/refs:/objects
for folder in "$p"/*/.lake/build/lib/lean; do
  lp+=:${folder/"$p"/\/packages}
done
exec bwrap --unshare-all --die-with-parent --new-session \
  --ro-bind /usr /usr --symlink usr/lib /lib --symlink usr/bin /bin \
  --dev /dev --proc /proc --tmpfs /tmp --dir /home \
  --ro-bind "$tc" /lean --ro-bind "$p" /packages \
  --ro-bind /var/tmp/verify-2600-r5-ram/gate-$N/audited/.lake/build/lib/lean /objects --ro-bind "$root" /review \
  --bind /var/tmp/verify-2600-r5-ram/refs /refs \
  --clearenv --setenv HOME /tmp --setenv PATH /lean/bin:/usr/bin:/bin \
  --setenv LEAN_PATH "$lp" --setenv LEAN_NUM_THREADS 2 --chdir /review \
  /lean/bin/lean -DautoImplicit=false -DrelaxedAutoImplicit=false "$@"

