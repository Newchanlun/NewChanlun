from pathlib import Path
import re
p = Path(__file__).resolve().parent
pack = (p/'PACK.md').read_text().splitlines()
quotes = {'108:14': pack[36].removeprefix('  > '), '108:36': pack[40].removeprefix('  > ')}
for name in ('RhythmF.lean','RhythmN.lean'):
    lines = (p/name).read_text().splitlines()
    indices = {}
    for i, s in enumerate(lines, 1):
        m = re.fullmatch(r'\[(108:\d+)\] (.*?)(?: -/)?', s)
        if m:
            assert quotes[m[1]] == m[2], (name, i)
            indices.setdefault(m[1],[]).append(i)
    print(name, indices)

