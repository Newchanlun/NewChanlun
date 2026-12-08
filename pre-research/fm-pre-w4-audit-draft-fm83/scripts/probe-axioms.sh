#!/usr/bin/env bash
set -eo pipefail
task=/var/tmp/fm-pre-w4-audit-draft-fm83
ship=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-draft-fm83
cd "$task/repo"
export FM_TMPDIR="$task/tmp"
source scripts/fm_env.sh
cd formal_math
python3 - "$ship/draft/formal_math" <<'PY'
import re
import sys
from pathlib import Path

root = Path(sys.argv[1])
mods = []
names = []
for source in sorted(root.rglob('*.lean')):
    name = '.'.join(source.relative_to(root).with_suffix('').parts)
    mods.append(name)
    names.extend(f'{name}.{t}' for t in
        re.findall(r'^theorem (\w+)', source.read_text(), re.M))
assert len(names) == 19, names
mods.append('Chan.Audit.Math.LiteralRefutations')
names.append('Chan.Audit.Math.LiteralRefutations.refute_b23_unconditionalHigherCenterWithoutLivenessLiteral')
Path('Fm83Probe.lean').write_text('module\n\n' + ''.join(f'import {n}\n' for n in mods)
    + '\n' + ''.join(f'#print axioms {n}\n' for n in names))
PY
lake env lean Fm83Probe.lean

