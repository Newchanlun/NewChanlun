from pathlib import Path
import subprocess as sp, time
T=Path('/var/tmp/fm-pre-verify-2643-r1')
def git(*args,data=None):
 return sp.run(['git','-C',str(T/'repo'),*args],input=data,capture_output=True,check=True).stdout
p='f81df3387696f5150830595359090e9ca9c735c9'
files=git('diff','--name-only','f8464b4','HEAD').decode().splitlines()
objs={}
for c,paths,out in [(p,[x for x in (T/'pack-files').read_text().splitlines() if '/draft/' not in x],'frozen')]+[(c,fs,'proof') for c,fs in [(c,[f for f in files if s in f or (s=='Proxy' and 'Center' in f)]) for c,s in [('c65511dcd20a8f131a0fd85d49203961e0ad2902','Proxy'),('9b1485cd636c019c196054e8e16142b9d6965c49','Delay'),('c6fd3fffc2c39f33c1ecba1bd6fa6e1d6df84c69','Settled')]]]:
 for path in paths:
  oid=git('rev-parse',c+':'+path).strip()
  objs.setdefault(oid,[]).append(T/out/Path(path).name)
for i in range(8):
 try:
  git('fetch','--no-tags','--no-write-fetch-head','--stdin','origin',data=b'\n'.join(objs)+b'\n');break
 except sp.CalledProcessError:
  if i==7:raise
  time.sleep(2)
for obj,paths in objs.items():
 data=git('cat-file','blob',obj)
 for pa in paths: pa.write_bytes(data)
