#!/bin/bash
set -eu
root=/var/tmp/fm-pre-w4-cex-fm40b
cat > "$root/MainChecks.lean" <<'LEAN_2625'
module

import ChanTest.Closeout2322Regressions

#check ChanTest.Closeout2322Regressions.w6
#check ChanTest.Closeout2322Regressions.w7
#check ChanTest.Closeout2322Regressions.w8
#check ChanTest.Closeout2322Regressions.w9
LEAN_2625
bash "$root/lean.sh" "$root/MainChecks.lean"
