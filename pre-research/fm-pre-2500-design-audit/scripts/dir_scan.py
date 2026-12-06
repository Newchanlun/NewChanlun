from pathlib import Path
import re
for top in ('Chan','ChanTest','ChanDyn','ChanChallenge','ChanExplore'):
 for p in sorted((Path('base')/top).rglob('*.lean')):
  s=p.read_text()
  # 逐字符跳过可嵌套注释，保留每行的坐标。
  i=0;d=0;out=[]
  while i<len(s):
   if s.startswith('/-',i):d+=1;out.extend('  ');i+=2
   elif d and s.startswith('-/',i):d-=1;out.extend('  ');i+=2
   elif not d and s.startswith('--',i):
    j=s.find('\n',i);j=len(s) if j<0 else j;out.extend(' '*(j-i));i=j
   else:out.append(s[i] if not d or s[i]=='\n' else ' ');i+=1
  decl=''
  for n,l in enumerate(''.join(out).splitlines(),1):
   m=re.search(r'^\s*(?:private\s+)?(?:noncomputable\s+)?(?:def|theorem|lemma|abbrev|structure|instance)\s+([^\s(]+)',l)
   if m:decl=m[1]
   if re.search(r'\.dir\b',l):print(f'{p}:{n} {decl} | {l.strip()}')
