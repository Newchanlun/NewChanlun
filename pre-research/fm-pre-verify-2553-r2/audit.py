import collections, functools, json, re, subprocess, yaml
from pathlib import Path
D=Path(__file__).parent; R=D/'build/repo'
def git(*args): return subprocess.check_output(['git','-C',R,*args])
B='f6012b17cb9b1f208b95c1fd444daa80a5776e47'
O='95f4a96454a04a70dfd2098263536bb14dac1d21'
H='b5fdf4871c0e06c03de6890259dd78ee60960078'
def blob(rev,p):return git('show',rev+':'+p)
def paths(a,b):return set(git('diff','--name-only','--no-renames',a,b).decode().splitlines())
pY='formal_math/formalization.yaml';pH='formal_math/HISTORY.md'
L={'formal_math/Chan/Audit/Literal/'+n+'.lean' for n in ('DynamicsAndAudit','OrderAndCenter','PenAndSegment','SignalsAndLevels')}
assert paths(B,H)==L|{pY,pH} and paths(O,H)=={pY,pH}
for p in sorted(L|{'formal_math/statement-lock.json','formal_math/Chan/Defs/Signal/Points.lean'}):
 a,b=(git('rev-parse',r+':'+p).strip() for r in (O,H));assert a==b
 print(p,a.decode())
draft=json.loads((D/'build/list.json').read_bytes())
for p in paths(B,H):
 s=orig=blob(B,p).decode()
 for r in draft:
  if r['file']!=p: continue
  a,b=r['old'],r['new']
  if r['id'] in ('R-42','R-43'):b=b.replace('三套基础','三套独立')
  assert orig.count(a)==s.count(a)==1
  s=s.replace(a,b)
 assert s.encode()==blob(O,p)
prev=(D/'build/prior.md').read_text().split('## 可直接应用的修订')[1]
pairs=re.findall(r'将「(.+?)」改为「(.+?)」',prev)
assert len(pairs)==4
for p in (pY,pH):
 s=blob(O,p).decode()
 for i in ([0,1,2] if p==pY else [2]):
  a,b=pairs[i];assert s.count(a)==1;s=s.replace(a,b)
 actual=blob(H,p).decode()
 diff=[i for i,(x,y) in enumerate(zip(s.splitlines(),actual.splitlines()),1) if x!=y]
 assert len(s.splitlines())==len(actual.splitlines())
 print(p,'与要求的逐字回放有差异的行',diff)
 assert diff==([1559] if p==pY else [28])
 assert s.replace('其中 LivenessHyp 是 Hypotheses 层的命名假设，另三项是 Defs 层的规格定义，其中 CanonicalUniqueSpec','LivenessHyp 是 Hypotheses 层的命名假设，另三项是 Defs 层的规格定义；CanonicalUniqueSpec')==actual
body=(D/'build/正文.md').read_text();assert pairs[3][1] in body and pairs[3][0] not in body
data=yaml.safe_load(blob(H,pY));base=yaml.safe_load(blob(B,pY))
fields=('disposition','delivery_state','audit_status','target_audit_status')
def statuses(rows):
 result={r['id']:tuple(r[k] for k in fields) for r in rows}
 assert len(result)==len(rows)==46;return result
assert statuses(data)==statuses(base)
def norm(s):return s.replace('`','').replace('**','')
hist=dict(re.findall(r'^- (B-\d+)（[^）]*）：(.+)$',norm(blob(H,pH).decode()),re.M))
assert len(hist)==35 and hist=={r['id']:norm(r['history_revision']) for r in data if r['history_revision']}
print('台账状态相等 46，修订一致 35')
@functools.cache
def lesson(k):
 f,=(R/'docs/chanlun/text/blog').glob(k+'-*.md');return f.read_text().splitlines()
def line(ref):
 k,n=ref.split(':');return lesson(k)[int(n)-1]
counts=collections.Counter();bad=[]
def check(ref,q,t,place,kind):
 counts[kind,t]+=1
 if not q or q not in line(ref): bad.append((place,ref,q))
for row in data:
 for c in row['citations']: check(c['cite'],c['quote'],c['tier'],row['id'],'台账')
for p in sorted(L):
 for i,s in enumerate(blob(H,p).decode().splitlines(),1):
  refs=list(re.finditer(r'\[(\d{3}:\d+)\]',s))
  if '引文：' in s: assert refs
  for m in refs:
   q=re.match(r'\s*「([^」]+)」',s[m.end():]);assert q,(p,i)
   check(m[1],q[1],2 if '二级旁证' in s[:m.start()] else 1,(p,i),'字面层')
print('指定引文',sorted(counts.items()),'总数',sum(counts.values()),'失败',len(bad));assert sum(counts.values())==673 and not bad
checks=[(ref,q) for r in draft for ref,q in r['check_verbatim']]
assert len(checks)==34 and all(q in line(ref) for ref,q in checks)
quotes=[('033:26','比……弱',2),('105:518','一旦这次的下跌最终完成……必然回到2990点之上',1),('102:428','按通常的情况下……是必然的事情',1),('093:26','有两种可能的情形，一、……',1),('093:30','三、……',1)]
for ref,q,n in quotes:
 for rev in (B,H):
  assert sum(blob(rev,p).decode().count('“'+q+'”') for p in paths(B,H))==n
 a,b=q.split('……');s=line(ref);assert a in s and (not b or b in s[s.index(a)+len(a):])
print('首提交逐字回放 51，草稿引文片段 34，明示节引句中 4、句尾 2')
