from pathlib import Path
from collections import Counter
import re,random
d=Path(__file__).resolve().parent
body=(d/'正文.md').read_text().splitlines()
src=d.parent/'fm-pre-verify-2563/build/src'; root=d/'build/candidate/formal_math'
def tokens(s):return re.findall(r'`([^`]+)`',s)
rows=[]
for row in (d/'build/配对').read_text().splitlines():
    f,l,x,vis,p,k,y=row.split('\t'); l=int(l); k=int(k); ns=p[:-5].replace('/','.'); assert y.startswith(ns+'.')
    yr=y[len(ns)+1:]; xr=x.split('.',1)[1]; anon='匿名' in xr
    hits=[]
    for i,line in enumerate(body,1):
        if not line.startswith('|') or not 42<=i<=284:continue
        cells=line.strip('|').split('|')
        if len(cells)<3:continue
        a,b,c=cells[:3]
        if f.endswith('Fm10dRegression.lean'):
            ok=(149<=i<=240 and f'第 {l} 行' in a and ((anon and '匿名' in a and 'example' in a) or x in tokens(a)) and p in tokens(b) and y in tokens(c))
        elif f in ('2320/Regressions.lean','2321/Regression.lean','2322/Regression.lean'):
            st,ed=({'2320':(56,100),'2321':(124,140),'2322':(275,284)})[f[:4]]
            ok=st<=i<=ed and (xr in tokens(a) or (anon and f'第 {l} 行' in a and 'example' in a)) and (yr in tokens(c) or ('同名保留于' in c and yr==xr and y.rsplit('.',1)[0]+'.*' in tokens(c))) and any(p in s for s in body[st-8:st-1])
        else:
            ok=Path(f).name in tokens(a) and (x in tokens(b) or (anon and f'第 {l} 行' in b and 'example' in b)) and p in tokens(c) and y in tokens(c)
        if ok:hits.append(i)
    sl=(src/f).read_text().splitlines()[l-1]; dl=(root/p).read_text().splitlines()[k-1]
    sname='example' if anon else x.split('.')[-1]; dest=y.split('.')[-1]
    assert re.search(r'\b'+re.escape(sname)+r'\b',sl) and re.search(r'\btheorem\s+'+dest+r'\b',dl),(f,l,p,k)
    if len(hits)!=1:print('缺失',f,l,x,y,hits)
    rows.append((f,l,x,p,k,y,hits,sl,dl))
print('覆盖',sum(len(r[6])==1 for r in rows),'总数',len(rows),'源文件分布',Counter(r[0] for r in rows))
def fmt(r):return f'{r[0]}:{r[1]} {r[2]} → {r[3]}:{r[4]} {r[5]} 正文 {r[6]}'
(d/'映射核对.txt').write_text('\n'.join(map(fmt,rows))+'\n')
picks=[0,1,6,10,17,31,43,51,52,70,100,135,143,144,150,160,161,165,170,171,174,178,184,190,214,228,241,245,249,252]
with (d/'抽查.txt').open('w') as h:
    for n in picks:
        r=rows[n]; print(fmt(r),r[-2].strip(),r[-1].strip(),sep='\n',file=h)
