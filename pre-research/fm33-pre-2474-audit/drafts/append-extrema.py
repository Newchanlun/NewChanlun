from pathlib import Path
from collections import defaultdict
import ast,re
log=Path('logs/extrema.log').read_text().splitlines()
defs=Path('NEW4/ChanTest/Table2474Input.lean').read_text()
vs={n:ast.literal_eval(v) for n,v in re.findall(r'def v(\w+)\s*: List Int := (\[[^\]]+\])',defs)}
metadata=dict(re.findall(r'\("([^"]+)",\s*\.\w+,\s*v(\w+),',defs))
rows=defaultdict(list)
for l in log:
    if not l.startswith('段|'): continue
    _,name,c,a,b,k,s,e,lo,hi,rlo,rhi,sk,ek=l.split('|')
    v=vs[metadata[name]]; i,j=int(a),int(b); xx=v[i:j+1]
    assert (v[i],v[j],min(xx),max(xx))==(int(s),int(e),int(lo),int(hi))
    if k!='O':
        rows[name,c].append(f'{a}→{b}{k}：{s}→{e}，[{lo},{hi}]，[{rlo},{rhi}]，'+('是' if sk=='true' else '否')+'/'+('是' if ek=='true' else '否'))
print('| 判例 | 候选4的已确认段 | 候选7的已确认段 |')
print('|---|---|---|')
for name in metadata:
    a,b=(rows[name,c] for c in ('4','7'))
    print('| '+name+' | '+('；'.join(a) or '无')+' | '+('同候选4' if a==b and b else ('；'.join(b) or '无'))+' |')
