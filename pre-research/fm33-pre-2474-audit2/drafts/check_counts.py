from pathlib import Path
import re,collections
s=Path('logs/enum.log').read_text()
small,large=s.split('=== RANDOM SAMPLES')
cells={}
fields='total bad start stop both'.split()
for idx,t in re.findall(r'端点合计 (\d): \{(.*?)\}',small,re.S):
 a={f:int(re.search(r'\b'+f+r' := (\d+)',t)[1]) for f in fields}
 assert a['bad']==a['start']+a['stop']-a['both']<=a['total']
 cells[int(idx)]=a
assert len(cells)==6
print('输入长度 1 至 10，起点 0，每项均按已确认段计数。')
for c in range(3):
 for j,label in [(0,'首段'),(1,'非首段'),(2,'合计')]:
  a=cells[2*c+j] if j<2 else {k:cells[2*c][k]+cells[2*c+1][k] for k in fields}
  print(['组合','主线','8b'][c],label,*(a[k] for k in fields),f"{100*a['bad']/a['total']:.3f}%")
q=[int(v) for v in re.findall(r'\[n=\d+\] total=(\d+)',small)]
assert len(q)==10
counts=[1]*6;up=True;model=[]
for n in range(10):
 counts=[sum(counts[:i] if up else counts[i+1:]) for i in range(6)]
 model.append(2*sum(counts));up=not up
assert q==model
print('逐长度独立 DP',q,'合计',sum(q))
for label,txt in [('全量',small),('随机',large)]:
 rows=re.findall(r'(?:长度|长样本) (\d+) 改写 #\[(.*?)\]',txt)
 grand=[sum(int(x.strip()) for x in v) for v in zip(*(vs.split(',') for _,vs in rows))]
 fromlog=list(map(int,re.search(r'改写合计 #\[(.*?)\]',txt)[1].split(',')))
 assert grand==fromlog
 print(label,'改写（组合、D1、D2、D3）',grand)
 for l in ['D1','D2','D3']:
  print(label,l,re.search(r'  '+l+r' .*: diffSegFull=(\d+) diffSegConf=(\d+) diffRowFull=(\d+)',txt).groups())
 if label=='随机':
  lens=re.findall(r'\[RND n=(\d+)\] total=(\d+) invalid=(\d+)',txt)
  assert len(lens)==8 and all(int(invalid)==0 and int(s)==5000 for _,s,invalid in lens)
  print('长样本数',sum(int(s) for _,s,_ in lens),'每个算法比较的前缀对',sum((int(n)-1)*int(s) for n,s,_ in lens))
