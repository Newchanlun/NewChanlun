from pathlib import Path
import re,collections
D=collections.defaultdict(dict)
for log in ['logs/trial.log','logs/probes.log']:
 for s in Path(log).read_text().splitlines():
  x=re.match(r'((?:Chan|ChanTest)/[^:]+\.lean):(\d+):(\d+): (?:error|warning)',s)
  if not x:continue
  file,line=x[1],int(x[2]);lines=(Path('baseline')/file).read_text().splitlines()
  for i in range(line-1,-1,-1):
   k=re.match(r'^(?:(?:private|protected|noncomputable|partial|unsafe|public) )*(?:theorem|def|abbrev|structure|inductive|lemma|instance)\s+([^ (:{]+)',lines[i])
   if k:break
  assert k,(file,line)
  D[file].setdefault((i+1,k[1]),[]).append(line)
print('独立编译器诊断，按声明去重。同条多处错误不重复计。')
for f,ds in sorted(D.items()):
 print(f,len(ds))
 for (line,n),hits in sorted(ds.items()): print(f'  {n}（声明 {line}；诊断 '+','.join(map(str,sorted(set(hits))))+'）')
print('总数',sum(map(len,D.values())))
