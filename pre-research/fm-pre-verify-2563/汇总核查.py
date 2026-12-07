from compare import *
import ast
s=(b/'axioms').read_text(); ax={n:tuple(sorted(x.strip() for x in a.split(',') if x.strip())) for n,a in re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s)}
assert set(ax)=={x.full for x in dest if not x.private}
bins=[(),('propext',),('Quot.sound','propext'),('Classical.choice','Quot.sound','propext')]
assert set(ax.values())<=set(bins)
ps=pr.split('## 公理汇总')[-1]
for mod,xs in ds.items():
 counts=C.Counter(ax[x.full] for x in xs if not x.private)
 line=next(l for l in ps.splitlines() if '.'+mod+'`' in l);want=[0,0,0,0]
 for c,a in re.findall(r'(\d+) 条（([^）]*)）',line):
  a=tuple(sorted(t.strip() for t in a.split(',') if t!='无公理'));want[bins.index(a)]=int(c)
 assert [counts[a] for a in bins]==want
print('公理',C.Counter(ax.values()))
r=(b/'gate.log').read_text();peak=ast.literal_eval(r.split('模块进程峰值KiB ')[1])
print('资源',[(m,round(peak.get(m+'.lean',0)/1024**2,3)) for m in ds])
print('归一文字相等',C.Counter((x.private,norm(x.txt)==norm(y.txt)) for x,y in pairs))
for x,y in pairs:
 if x.private:
  if not ('`'+x.n+'`' in pr or '`Paper.'+x.n+'`' in pr):print('索引待补',x.n,y.full)
print('禁用项',[(w,sum(len(re.findall(r'(?<!\w)'+w+r'(?!\w)',f.read_text())) for f in files)) for w in ['sorry','admit','native_decide','axiom','unsafe','implemented_by','partial','#eval']])
