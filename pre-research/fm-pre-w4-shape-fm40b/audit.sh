#!/bin/bash
set -eu
root=/var/tmp/fm-pre-w4-shape-fm40b
cd "$root"
bash kernel-fields.sh > fields.log 2>&1
python3 - <<'PY'
from pathlib import Path as P
import re
names=re.findall(r'^theorem (\w+)',P('Fm40bWitnesses.lean').read_text(),re.M)
P('Axioms.lean').write_text('import Fm40bWitnesses\n'+''.join('#print axioms ChanTest.StructImpulseWitnesses.'+n+'\n' for n in names))
PY
bash vmlean.sh lean "$root/Axioms.lean" > axioms.log 2>&1
! grep -Eq 'sorryAx|error:' axioms.log
