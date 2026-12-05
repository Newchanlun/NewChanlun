from pathlib import Path
import re, collections
def name(k):
 m={'79_upper':'79-上图','79_lower':'79-下图','79_lower_mod':'79-下图改','79_upper_nt1':'79-上图去并列甲','79_upper_nt2':'79-上图去并列乙','78_52':'078:52','67_28_up':'067:28-上','67_28_down':'067:28-下'}
 return m.get(k,k.replace('_','-'))
src=Path('NEW4/ChanTest/ComboHullCases.lean').read_text()
exp={}
for k,body in re.findall(r'theorem hull_confirmed_(\w+)\s*:\s*confirmedHullSummaries q\w+ =\s*(.*?) := by decide \+kernel',src,re.S):
 rows=[]
 for row in re.findall(r'some ⟨([^⟩]+)⟩',body):
  a,b,d,t,sp,ep,rl,rh,al,ah,so,eo=[x.strip() for x in row.split(',')]
  rows.append([a,b,'N' if t=='.noGap' else 'F',sp,ep,al,ah,rl,rh,so,eo])
 exp[name(k)]=rows
prev={}
for line in Path('../fm33-pre-2474-audit/logs/extrema.log').read_text().splitlines():
 f=line.split('|')
 if len(f)>2 and f[2]=='7':
  if f[0]=='判例':prev[f[1]]=[]
  if f[0]=='段' and f[5]!='O':prev[f[1]].append(f[3:])
assert len(prev)==len(exp)==26 and prev==exp,(prev.keys(),exp.keys())
for k,v in exp.items():print(k,'；'.join(' '.join(r) for r in v) or '无','一致')
print('段数',sum(map(len,exp.values())))

