from pathlib import Path as P
import re,collections
part=P('sources/pr2563.md').read_text().split('## 见证分类清单')[1].split('## 七步闸门')[0]
sec=part.split('### (a)')[1].split('### 规则调用与接口覆盖')[0],part.split('### (b)')[1].split('### (c)')[0],part.split('### (c)')[1]
# Inventory mainline public theorem names at definition sites, hence aliases with the same basename remain distinct.
mods=['ChanTest/Closeout2320Regressions','ChanTest/Closeout2321Regressions','ChanTest/Closeout2322Regressions','ChanTest/Closeout2320Witnesses','ChanTest/Closeout2322Witnesses','ChanTest/Fm10dBaseRegressions','ChanTest/Fm10dBaseRegressionsB','Chan/Proofs/DivergenceCloseout']
idx=collections.defaultdict(list)
for mod in mods:
 f=mod+'.lean';lines=P('checkout/formal_math',f).read_text().splitlines()
 for i,l in enumerate(lines):
  m=re.match(r'theorem ([\w?]+)\b',l)
  if not m:continue
  j=i
  while j<len(lines)-1 and not re.search(r':=\s*(?:by\b|$)',lines[j]):j+=1
  idx[m[1]].append((mod,i+1,'\n'.join(lines[i:j+1]).split(':= by')[0]))
ignore={'w9_to_w12c_segDualOK','w17a_rejects_unobserved_lower_span'} # L3 text cross points to (a), mirror check explicitly excluded
classified={}
for c,s in zip('abc',sec):
 names=[n.rsplit('.',1)[-1] for n in re.findall(r'`([\w.?]+)`',s)]
 for n in names:
  if n not in idx or n in {'w9_to_w12c_segDualOK','w4','w9'} or c=='c' and n=='w17a_rejects_unobserved_lower_span':continue
  classified[n]=c
pr=P('sources/pr2574.md').read_text()
rows=re.findall(r'^\| \(([abc])\) \| ([^|]+) \| `([^\x60]+)` \| ([^|]+) \| (B-\d+) \|$',pr,re.M)
assert {r[2].split('.')[-1] for r in rows}==set(classified),(set(classified)-{r[2].split('.')[-1] for r in rows})
suffix=dict(re.findall(r'^(B-\d+) (.*)$',P('logs/新增文字.txt').read_text(),re.M))
out=[]
for c,t,n,obj,b in rows:
 short=n.rsplit('.',1)[1];assert c==classified[short]
 matches=[i for i in idx[short] if n.startswith(i[0].replace('/','.')+'.')]
 assert len(matches)==1
 mod,line,body=matches[0]
 reg=[k for k,v in suffix.items() if re.search(re.escape(n)+r'(?![A-Za-z_0-9])',v)]
 assert reg==[b],(n,reg,b)
 out.append(f'{c} {b} {t} {n} {mod}:{line}\n{body}')
P('logs/见证陈述.txt').write_text('\n\n'.join(out))
print(len(classified),collections.Counter(classified.values()),len(rows),collections.Counter(r[0] for r in rows),len(set(r[2] for r in rows)))
