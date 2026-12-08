"""用完整短键清单和闭区间交、并的定义找寻最小见证。"""
from pathlib import Path
import json
d=Path(__file__).parent
def iv(k):
    return [(min(a,b), max(a,b)) for a,b in zip(k,k[1:])]
def bounds(s): return max(i[0] for i in s), min(i[1] for i in s)
def fails(k):
    s=iv(k)
    return any(lo>hi for lo,hi in (bounds(s[i:i+3]) for i in range(len(s)-2)))
def differs(k):
    s=iv(k)[:3]
    lo,hi=bounds(s)
    return lo<=hi and lo!=min(u for u,v in s)
expect={}
for tag,p,top in [('overlap',fails,5),('separate',differs,4)]:
    for n in range(3,top+1):
        hits=[k for k in json.loads((d/f'keys-{n}.json').read_text()) if p(k)]
        print(tag,n,len(hits), min(hits) if hits else None)
        if hits: expect.setdefault(tag,min(hits))
(d/'minimum.json').write_text(json.dumps(expect))
