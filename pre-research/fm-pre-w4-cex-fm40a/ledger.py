from pathlib import Path
from collections import Counter
from bisect import bisect_right
import re
D=Path(__file__).resolve().parent
names=re.findall(r'^theorem (\w+)',(D/'Fm40aStmts.lean').read_text(),re.M)
probes={i:[] for i in range(1,63)}
for tac in ['rfl','decide','simp','omega','grind','aesop']:
    lines=(D/f'Probe_{tac}.lean').read_text().splitlines()
    starts=[j for j,l in enumerate(lines,1) if l.startswith('example')]
    errors=re.findall(r'Probe_\w+\.lean:(\d+):\d+: error:',(D/f'{tac}.log').read_text())
    failed={bisect_right(starts,int(e)) for e in errors}
    assert len(starts)==62 and 0 not in failed and errors
    for i in range(1,63):
        if i not in failed:probes[i].append(tac)
cnt=Counter()
def check(i,result,n=1):
    assert result,(i,names[i-1])
    cnt[i]+=n
def row(i,domain,why):
    n=cnt[i]
    assert n>0 and not (D/'内核.log').read_text()
    note='、'.join(probes[i]) or '无'
    line=f'| `{names[i-1]}` | 无反例；{domain}；{n:,} | {note} | 可冻结 | {why} |\n'
    with (D/'REPORT.md').open('a') as f:f.write(line)

