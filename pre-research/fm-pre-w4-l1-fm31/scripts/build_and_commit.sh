#!/usr/bin/env bash
set -euo pipefail
msg_title="$1"
orb -m ubuntu bash -lc '
  set -euo pipefail
  export PATH="$HOME/.elan/bin:$PATH"
  cp /mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm31/work/FractalBasics.lean /var/tmp/fm-pre-w4-l1-fm31/repo/formal_math/Chan/Proofs/FractalBasics.lean
  cd /var/tmp/fm-pre-w4-l1-fm31/repo/formal_math
  LEAN_NUM_THREADS=4 lake build --wfail Chan.Proofs.FractalBasics
'
orb -m ubuntu bash -lc "
  set -euo pipefail
  cd /var/tmp/fm-pre-w4-l1-fm31/repo
  git add formal_math/Chan/Proofs/FractalBasics.lean
  git -c user.name='逢亮' -c user.email='221749430+xy7365527-lang@users.noreply.github.com' commit -m '${msg_title}' -m '作者模型：gemini-4-neon。'
  git rev-parse HEAD
"
