import re
from pathlib import Path
def count(v,n):
 up=down=[1]*(v+1)
 for _ in range(n):
  up,down=[sum(down[:i]) for i in range(v+1)],[sum(up[i+1:]) for i in range(v+1)]
 return sum(up)+sum(down)
for f,tag in [('ENUM_2476','DOMAIN'),('ENUM_2476_G','G_DOMAIN')]:
 t=Path('../fm-pre-2476-nine/'+f+'.log').read_text()
 ds=re.findall(tag+r' 0\.\.(\d+) LEN (\d+) \(total=(\d+)',t)
 for v,n,tot in ds: assert count(int(v),int(n))==int(tot)
 print(f,len(ds),'个域合计',sum(int(t) for _,_,t in ds))
 if tag=='DOMAIN':
  for m in re.finditer(r'=== DOMAIN 0\.\.(\d+) LEN (\d+).*?PART_D path2=(\d+).*?fail_lt9=(\d+), fail_ge9=(\d+)\).*?both=(\d+) expOnly=(\d+) constOnly=(\d+)',t,re.S):
   v,n,p,lt,ge,b,e,c=map(int,m.groups());print(v,n,'首块无构造',round(100*(lt+ge)/p,3) if p else None,'并集差异',round(100*(e+c)/(b+e+c),3) if b+e+c else None)
 else:
  for s in t.split('=== G_DOMAIN ')[1:]:
   counts=list(map(int,re.findall(r'l1NonAlt=(\d+)',s)[:4]));print(s.split(' (')[0],counts)
