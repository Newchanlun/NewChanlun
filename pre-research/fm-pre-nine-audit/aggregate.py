from pathlib import Path
from collections import Counter
import itertools
A=Path(__file__).resolve().parent
expected={''.join(map(str,q)) for q in itertools.product(range(5),repeat=4) if (q[0]-q[1])*(q[1]-q[2])<0 and (q[1]-q[2])*(q[2]-q[3])<0}
counts={n:[0]*12 for n in range(9,13)}; seen=set();bad=[]
for line in (A/'shards.log').read_text().splitlines():
 t=line.split()
 if len(t)>1 and t[1]=='COUNTER':bad.append(line);continue
 tag,kind,v,n,*x=t; n=int(n);assert kind=='C' and v=='4' and tag in expected and (tag,n) not in seen
 assert len(x)==12;seen.add((tag,n));counts[n]=[i+int(j) for i,j in zip(counts[n],x)]
assert len(seen)==len(expected)*4,(len(seen),len(expected))
print(f'{len(expected)} 个互斥四顶点前缀，每个分片均完成 9、10、11、12 段。')
print('n total carryL1 regL1 same diff invalid regEmptyCarryNonempty emptyOther changedChains earlierConfirmedBlockChecks Ncounter depth2')
tables={int(r.split()[1]):r.split() for r in (A/'finite.log').read_text().splitlines()[1:] if r.startswith('4 ')}
for n,b in counts.items():
 print(n,*b);c=tables[n]
 assert b[:5]==list(map(int,c[2:7])) and b[6]==int(c[11]) and b[7]==int(c[12])
print('INPUTS',sum(b[0] for b in counts.values()),'CONFIRMED_BLOCK_COMPARISONS',sum(b[9] for b in counts.values()))
print('independent finite census agreement on all four metrics and empty-gap counts')
print('\n'.join(bad) if bad else 'no counterexample emitted')
