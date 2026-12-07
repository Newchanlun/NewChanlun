from quotes import *
refs=defaultdict(set)
for l in (out/'叙述引据.txt').read_text().splitlines():
 p,n,r,_=l.split('\t');refs[p,int(n)].add(r)
results=[]
for p in prosefiles():
 for n,l in enumerate(p.read_text().splitlines(),1):
  if l.startswith(('    - cite:', '      quote:')):continue
  if p.suffix=='.lean':l=re.sub(r'(?:\[二级旁证\]\s*)?\[\d{3}:\d+\]\s*「.*?」','',l)
  ss=refs[p.name,n]
  if not ss:continue
  for m in re.finditer(r'“([^”]+)”|「([^」]+)」',l):
   q=m[1] or m[2]; hits=[r for r in ss if q in target(r)]
   results.append((p.name,n,q,','.join(sorted(hits)),' / '.join(l[max(0,m.start()-30):m.start()].replace(chr(0x2014),' ').split())))
(out/'叙述全部引号.txt').write_text('\n'.join('\t'.join(map(str,x)) for x in results)+'\n')
seen=set()
for p,n,q,hit,ctx in results:
 if hit or q in seen:continue
 seen.add(q);print(p[:5],n,ctx,':',q)
