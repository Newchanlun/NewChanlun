from pathlib import Path
import re
B=Path('build/pin/docs/chanlun/text/blog')
files=sorted(B.glob('[0-9][0-9][0-9]*.md'))
R=Path('REPORT.source.md').read_text()
note=re.compile(r'[（(](?:[^()（）]{0,4}注[:：]|娇[:：])')
def stripnotes(t):
 return re.sub(r'[（(](?:[^()（）]{0,4}注[:：]|娇[:：])[^)）]*[)）]','',t)
def lines(f):return f.read_text().splitlines()
def mark(ls):return next((n for n,l in enumerate(ls,1) if '↑正文' in l),None)
with Path('logs/quotes.log').open('w') as o:
 for row in re.findall(r'^\| \x60(\d\d\d):([\d-]+)\x60 \|.*$',R,re.M):
  k,inds=row; a,*z=map(int,inds.split('-'));b=z[-1] if z else a
  rr=next(l for l in R.splitlines() if l.startswith('| \x60'+k+':'+inds+'\x60'))
  claim=rr.split('|')[-2];qt=re.findall('「([^「」]+)」',claim)
  ls=lines(next(B.glob(k+'-*')));m=mark(ls)
  tt='\n'.join(ls[a-1:b]); ss=''.join(t.strip() for t in tt.splitlines())
  print(f'{k}:{inds} 界={m} '+('界前' if b<m else '界后')+' 行首注='+str(bool(note.match(tt)))+' 行内或行首注='+str(note.findall(tt)),file=o)
  for q in qt:print('  '+('逐字连续' if q in tt else ('仅跨行或去注后相符' if q in stripnotes(ss) else '不逐字'))+' '+q,file=o)
  print(tt,file=o)
ex=re.compile(r'(高低点|最高.{0,8}最低|最高点|最低点|高点.{0,5}低点|极值|[顶底]点).{0,65}(?:端点|起[始点]|开始|结[束尾]|末端)|(?:端点|开始点|起[始点]|结束位置|结束点).{0,65}(?:高低点|最高|最低|极值)')
sm=re.compile(r'小转大|小级别.{0,18}(?:大级别|转大|引发大)|小背[驰弛].{0,10}大转折|背[驰弛]级别小于|次级别.{0,8}背[驰弛].{0,12}(?:大级别|本级别|转折)')
with Path('logs/corpus.log').open('w') as o:
 print('有编号文件',len(files),file=o)
 for f in files:
  ls=lines(f);mk=mark(ls)
  if not mk:print('无分界',f.name,file=o)
  end=mk-1 if mk else len(ls)
  el=[];sl=[]
  for n,l in enumerate(ls[:end],1):
   if n<10 or l.lstrip().startswith(('#','![')) or note.match(l.strip()):continue
   t=stripnotes(l)
   if ex.search(t):el.append(n)
   if sm.search(t):sl.append(n)
  if el or sl:print(f.name,'极值候选',el,'转折候选',sl,file=o)
  if el and sl or f.name[:3] in ('043','044','053','056','070','072','077','078'):
   for j in sorted(set(el+sl)): print(f'{f.name[:3]}:{j}',ls[j-1],file=o)

