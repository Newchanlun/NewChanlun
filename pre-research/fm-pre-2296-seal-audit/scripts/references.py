from pathlib import Path
import json,re
w=Path(__file__).resolve().parents[1]; f=w/'checkout/formal_math';l=w/'logs'
known=set(json.loads((f/'statement-lock.json').read_text()))|{x['name'] for x in json.loads((l/'symbols.json').read_text())}
modules={'.'.join(p.relative_to(f).with_suffix('').parts) for p in f.rglob('*.lean')}
def extract(p):
 for i,line in enumerate(p.read_text().splitlines(),1):
  for m in re.finditer(r"(?<![\w.])(?:Chan(?:Test|Dyn|Explore|Challenge)?\.)[A-Za-z_][A-Za-z0-9_.?']*",line):
   name=m[0].rstrip('.')
   yield i,name,'声明' if name in known else ('模块' if name in modules else '未匹配')
paths=[f/'formalization.yaml',f/'HISTORY.md',*(f/'Chan/Defs').rglob('*.lean'),*(f/'Chan/Hypotheses').rglob('*.lean'),*(f/'Chan/Audit/Literal').rglob('*.lean')]
out=[]
for p in paths:
 for i,n,status in extract(p):out.append(f'{p.relative_to(f)}:{i}\t{status}\t{n}')
(l/'全限定名引用.txt').write_text('\n'.join(out)+'\n')
