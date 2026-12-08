from pathlib import Path
import json
import re
import subprocess

d = Path(__file__).resolve().parent
idx = json.loads(subprocess.check_output(['orb','python3',str(d/'inventory.py'),'index'],text=True))
sc = subprocess.check_output(['orb','python3',str(d/'inventory.py'),'counts'],text=True)
assert (d/'counts.log').read_text()==sc
rows = [line.split() for line in sc.splitlines()[1:]]
for n in range(2622,2626):
    s=(d/f'closeout-{n}.md').read_text()
    text,check=s.split('\n### 自查表\n')
    names=set(re.findall(r'[\x60]((?:Chan|ChanTest)\.[\w.?\x27]+)[\x60]',text))
    locs={nm:(f,int(i)) for nm,f,i in re.findall(r'^\| [\x60]([^\x60]+)[\x60] \| [\x60]([^:\x60]+)[\x60]:(\d+) \|$',check,re.M)}
    assert names==locs.keys(), (n,names ^ locs.keys())
    for nm,loc in locs.items():
        assert idx[nm]==[list(loc)],(n,nm)
    for ticket,f,k in rows:
        if ticket==str(n):
            assert f'| {chr(96)}{f}{chr(96)} | {k} |' in text,(n,f,k)
    for i in (7505009624,7505800463,7505982674,7506877486,7506975931,7507508432):
        assert f'/pull/2635#issuecomment-{i}' in text,(n,i)
    if n!=2625:
        for i in (7508701453,7509883246,7510632725):
            assert f'/pull/2643#issuecomment-{i}' in text,(n,i)
    assert not any(c in s for c in ('—','–','🤖','全部解决','充分证明')),n
    print(n, len(locs),'条声明定位、逐文件计数与应列独审链接对齐')
