import subprocess as S, os, time, sys, re, threading
from pathlib import Path
d=Path.cwd(); repo=d/'build/checkout'; w=Path('/tmp/fm-pre-verify-2563-kernel'); assert not w.exists()
cmd=['python3','-I',repo/'formal_math/verification/runner/run.py','--repo',repo,'--base','74f4d38f7e3ded7075ea71effb9f2c0ef46e5e47','--head','299890b4eec78045f94551165b4b5dcf9beba0bb','--branch','proof/2557-closeout-regressions','--workdir',w,'--packages','/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages']
p=S.Popen(cmd,stdout=S.PIPE,stderr=S.STDOUT,text=True); flag=False; peak=0; mods={}
def sample():
 global peak
 while p.poll() is None:
  if flag:
   rows=S.check_output(['ps','-eo','pid=,ppid=,rss=,args='],text=True).splitlines(); children={}
   for row in rows:
    v=row.split(None,3)
    if len(v)==4: children.setdefault(int(v[1]),[]).append((int(v[0]),int(v[2]),v[3]))
   stack=[p.pid]; rss=0
   while stack:
    for c,r,a in children.get(stack.pop(),[]):
     stack.append(c); rss+=r
     m=re.search(r'([^/ ]+\.lean)(?: |$)',a)
     if m and re.search(r'/lean\s',a): mods[m[1]]=max(mods.get(m[1],0),r)
   peak=max(peak,rss)
  time.sleep(.30)
t=threading.Thread(target=sample);t.start()
for l in p.stdout:
 print(l,end='',flush=True)
 if l.startswith('FM STEP 5 shape GREEN'): flag=True
 if l.startswith('FM STEP 6'): flag=False
p.wait();t.join();print('退出码',p.returncode,'构建进程树抽样峰值KiB',peak,'模块进程峰值KiB',mods);sys.exit(p.returncode)
