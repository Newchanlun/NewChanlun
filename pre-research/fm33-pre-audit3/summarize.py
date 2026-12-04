from pathlib import Path
import re,ast,collections
from functools import reduce
sums=collections.defaultdict(collections.Counter)
sx=collections.defaultdict(list)
def kv(line):
 return {k:int(v) for k,v in re.findall(r'(\w+)=(\d+)',line)}
shards=sorted([*Path('logs').glob('enum-up*'),*Path('logs').glob('enum-down*')])
assert len(shards)==8
for f in shards:
 lines=f.read_text().splitlines()
 assert len(lines)==9,(f,lines)
 for line in lines:
  row=kv(line); n=row.pop('n'); sums[n].update(row)
  sx[n].extend(ast.literal_eval(line.split('examples=')[1]))
keys=list(sums[3]); print('笔数 '+' '.join(keys))
for n,r in sorted(sums.items()): print(n,*[r[k] for k in keys])
# Count alternating sequences independently by DP, starting in either direction.
a=[1]*5
for n in range(1,12):
 a=[sum(a[:i]) if n%2 else sum(a[i+1:]) for i in range(5)]
 if n>=3: assert 2*sum(a)==sums[n]['chains']
for low,hi in [(4,11),(3,10)]:
 r=sum((sums[n] for n in range(low,hi+1)),collections.Counter())
 print('笔数',low,'..',hi,dict(r))
n=min(n for n in sx if sx[n])
print('shortest:',n,'pens; first two at minimum length:',sorted(sx[n])[:2])
rows=[kv(f.read_text()) for f in sorted(Path('logs').glob('enum-random*'))]
assert set(r['n'] for r in rows)==set(range(11,21))
for lo,hi in [(12,20),(11,19),(11,20)]:
 print('随机笔数',lo,'..',hi,dict(sum((collections.Counter({k:v for k,v in r.items() if k not in ['n','seed']}) for r in rows if lo<=r['n']<=hi),collections.Counter())))
s=Path('logs/Axioms.log').read_text().splitlines()
allA=set(); counts=collections.Counter()
for l in s:
 m=re.fullmatch(r"'([^']+)' (depends on axioms: \[(.*?)\]|does not depend on any axioms)",l)
 assert m,l
 q=set((m.group(3) or '').split(', '))-{''};allA.update(q);counts[str(sorted(q))]+=1
print('axioms',len(s),sorted(allA),dict(counts))
assert allA<={'propext','Quot.sound','Classical.choice'}
for f in ['logs/build-default.log','logs/build-wfail.log']:
 s=Path(f).read_text()
 print(f,'built=',len(re.findall(r'Built (ChanExplore\.|ChanTest\.)',s)),'warnings=',len(re.findall(r'\bwarning:',s,flags=re.I)),s.splitlines()[-1])
for a,b in [('logs/base-m4a.log','logs/AbsorbEval.log'),('logs/base-m4b.log','logs/AbsorbBEval.log')]:
 print('Output matches baseline:',a,Path(a).read_bytes()==Path(b).read_bytes())
