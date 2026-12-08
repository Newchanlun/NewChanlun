from pathlib import Path
import json,re
p=Path('REPORT.md')
r=p.read_text()
rows=json.loads(Path('probes.json').read_text())
assert re.findall(r'^\| `(\w+)` \| 无反例；',r,re.M)==[x[1] for x in rows]
assert r.count('| 可冻结 |')==27 and '## 3.' not in r
assert Path('witness.log').stat().st_size==0
assert Path('strong.log').read_text().splitlines()==['强幂等 4 444444','乱填字段读方向 4 29042','强幂等 3 37324','乱填字段读方向 3 10514']
nums=[list(map(int,l.split())) for l in Path('enum.log').read_text().splitlines()]
assert len(nums)==54
lengths=[sum(s**n for n in range(6)) for s in [120,72]]
assert [n for i,k,n,h in nums if i==27]==[2*x for x in lengths]
assert all('error' not in Path(x).read_text().lower() for x in ['existing.log','controls.log'])
with p.open('a') as out:
    out.write(Path('conclusion.txt').read_text())
