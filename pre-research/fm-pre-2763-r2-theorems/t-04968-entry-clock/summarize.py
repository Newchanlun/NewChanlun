"""Compare complete prefix clocks to the reference tape and identify the first causal witnesses."""
import csv
import json
import os
from pathlib import Path
from collections import Counter
from extract import extract
from clocks import matches, root, rows

data=list(rows())
assert [x[0] for x in data]==list(range(1196,2462))
quote_path=Path(os.environ.get('TO43_TAPE_CSV',root.parent/'fund-to43-struct-exit'/'tape.csv'))
with quote_path.open() as f: quotes=list(csv.DictReader(f))
positive={'net':[],'start':[]}
first_leg={}
for n,q,(u,m,bl,z,lp,up,um,uz,l) in data:
    assert all(int(quotes[n-1][k])==q for k in ['low','high','close','ask','bid']) and int(quotes[n-1]['allocated_qty'])==1
    assert len(u)==len(bl)==len(m)-1 and len(l)>=m[-1] and [x[:2] for x in bl]==list(map(list,zip(m,m[1:])))
    for j,s in enumerate(u):
        span=quotes[s[4]:s[5]+1]; assert span
        assert [int(span[0]['close']),int(span[-1]['close']),min(int(r['low']) for r in span),max(int(r['high']) for r in span)]==s[:4]
    if n<=2008:
        ad={mode:[i for i in range(5,len(u)-1) if matches(u[:i+2],i,mode)] for mode in ['net','start']}
        assert ad['net']==ad['start'] and ad['net'] in ([],[5])
    if n==1196:continue
    for i in range(5,len(u)-2):
        for mode in positive:
            if matches(u,i,mode) and u[i+2][3]<=u[i][3]:
                positive[mode].append((n,q,i,m[i:i+4],u[i:i+3],lp[i+3],up[i+3]))
    for width in range(1,4):
        if len(u)>=5+width:
            first_leg.setdefault(width,(n,q,u[4+width]))
assert first_leg[1][0]==1504 and first_leg[2][0]==1616 and first_leg[3][0]==1952
for k,expected in [('net',(2008,27184)),('start',(1952,26386))]:
    n,q,i,marks,legs,sub,op=positive[k][0]
    assert (n,q)==expected and i==5 and not any(sub+op)
    print(f'{k} FIRST={n} quote={q} i={i} cuts={marks} legs={legs} same_source_sells(sub/op)={sub}/{op}')
frozen=[n for n,q,x in data if x[0][4]==data[0][2][0][4]]
assert frozen==list(range(1196,1252))
assert all(x[0][4][5]!=1182 for n,q,x in data if n>=1252)
assert all(all(b[3]!=2 for b in x[2]) for n,q,x in data)
print('ENTRY source-last 1182 zero-based present only 1196..1251. No completed lower uptrend in 1196..2461.')
assert next(n for n,q,x in data if any(a>=4 for a,b in x[7]))==1952
assert next(n for n,q,x in data if any(any(p[:3]) for p in x[5]))==2461
print('BASELINES: new upper center 1952; first regular operation-level sell 2461; 1196..2461 inclusive / contiguous.')
native=(root/'logs/open.log').read_text().splitlines()
actual=[tuple(map(int,r.split()[1:])) for r in native if r.startswith('checked ')]
expected=[(n,g['marks'][7],j) for g in extract() for n in g['ns'] for j in (g['steps'][-1][5],g['steps'][-1][5]+1) if j<n]
assert [a[:3] for a in actual]==expected
wins=[r for r in native if r.startswith('window ')]
assert {int(r.split()[1].split('=')[1]) for r in wins}=={1910,1911} and len(wins)==4 and all('branch=2' in r and r.endswith('extreme=false') for r in wins)
print(f'NATIVE OPEN: {len(actual)} valid frames / {len(set(x[0] for x in actual))} live A/D prefixes. Windows only at 1910,1911. None pass MakesNewExtreme.')
print('A/D/U first listed',first_leg)
