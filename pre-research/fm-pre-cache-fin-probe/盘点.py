import os,stat,time,datetime,hashlib,subprocess
from pathlib import Path
U=datetime.timezone.utc
def utc(t):
 s,n=divmod(t,10**9)
 return datetime.datetime.fromtimestamp(s,U).strftime('%Y-%m-%dT%H:%M:%S')+f'.{n:09}Z'
D=Path('/Volumes/AgentStorage/fm')
P=D/'lake/infra-2312-b-env-gates-2428b08ce810d112/packages'
R=Path('mathlib/.lake/build/lib/lean/Mathlib/Algebra/BigOperators/Fin.olean')
F=P/R
print('文件 字节 inode mtime(UTC) ctime(UTC) SHA-256')
for f in sorted(F.parent.glob('Fin.*')):
 s=f.stat()
 print(f.name,s.st_size,s.st_ino,utc(s.st_mtime_ns),utc(s.st_ctime_ns),hashlib.sha256(f.read_bytes()).hexdigest(),s.st_nlink,oct(stat.S_IMODE(s.st_mode)),s.st_uid,s.st_gid)
end=time.time_ns(); start=end-86400*10**9
print('窗口',utc(start),utc(end))
counts=[0]*4; examples=[[] for _ in counts]; errs=[]; tot=links=0
for root,ds,fs in os.walk(P,onerror=errs.append):
 for n in fs+ds:
  p=Path(root)/n;s=p.lstat()
  if stat.S_ISDIR(s.st_mode):continue
  tot+=1;links+=s.st_nlink>1
  m=start<=s.st_mtime_ns<=end;c=start<=s.st_ctime_ns<=end
  for i,b in enumerate([m,c,m or c,stat.S_ISLNK(s.st_mode) and (m or c)]):
   if b:
    counts[i]+=1
    if len(examples[i])<8:examples[i].append(str(p.relative_to(P)))
print('非目录项 多硬链接项 错误',tot,links,errs)
for k,n,ex in zip(['mtime','ctime','并集','其中符号链接'],counts,examples):print(k,n,ex)
