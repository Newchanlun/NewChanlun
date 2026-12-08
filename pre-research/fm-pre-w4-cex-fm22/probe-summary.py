import re
from pathlib import Path
d = Path(__file__).parent
s = (d / 'Fm22Stmts.lean').read_text().splitlines()
# theorem start lines (1-based) and their sorry line
thms = []
for i, line in enumerate(s, 1):
    m = re.match(r'theorem (\w+)', line)
    if m:
        thms.append([m.group(1), i, None])
for t in thms:
    for j in range(t[1], len(s) + 1):
        if s[j - 1].strip() == 'sorry':
            t[2] = j
            break
out = []
for tac in ['rfl', 'decide', 'simp', 'omega', 'grind', 'aesop']:
    log = (d / f'Probe_{tac}.log').read_text()
    errlines = set(int(m.group(1)) for m in re.finditer(r'Probe_%s\.lean:(\d+):\d+: error' % tac, log))
    row = []
    for name, start, sl in thms:
        # error located between theorem start and sorry line (inclusive)
        failed = any(start <= e <= sl for e in errlines)
        row.append((name, 'fail' if failed else 'CLOSED'))
    out.append((tac, row))
for tac, row in out:
    closed = [n for n, r in row if r == 'CLOSED']
    print(tac, 'closed:', closed if closed else 'none')
