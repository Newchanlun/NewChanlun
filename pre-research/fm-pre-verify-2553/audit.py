import re,sys,json,yaml,subprocess,collections
from pathlib import Path
from itertools import groupby
from functools import cache
def git(*args):return subprocess.check_output(['git',*args])
def base(p):return git('show','origin/main:'+str(p)).decode()
rs=json.loads(Path('../list.json').read_bytes())
files={Path(x['file']) for x in rs}
assert files==set(map(Path,git('diff','--name-only','origin/main','HEAD').decode().splitlines()))
for p in sorted(files):
 s=base(p)
 for r in [x for x in rs if x['file']==str(p)]:
  a,b=r['old'],r['new']
  if r['id'] in ['R-42','R-43']:b=b.replace('三套基础','三套独立')
  assert base(p).count(a)==1 and s.count(a)==1,r['id']
  s=s.replace(a,b)
 assert s.encode()==p.read_bytes()
 if p.suffix=='.lean':
  def erase(s):
   depth=0;res=[];i=0
   while i<len(s):
    if s.startswith('/-',i):depth+=1;i+=2;continue
    if depth and s.startswith('-/',i):depth-=1;i+=2;continue
    if not depth:res.append(s[i])
    i+=1
   assert depth==0
   return ''.join(res)
  assert erase(base(p))==erase(s)
print('逐字回放',len(rs),len(files))
data=yaml.safe_load(Path('formal_math/formalization.yaml').read_bytes());d0=yaml.safe_load(base('formal_math/formalization.yaml'))
assert len(data)==len(d0)==46 and len(set(r['id'] for r in data))==46
assert all({k:v for k,v in a.items() if k in ['id','disposition','delivery_state','audit_status','target_audit_status']}=={k:v for k,v in b.items() if k in ['id','disposition','delivery_state','audit_status','target_audit_status']} for a,b in zip(data,d0))
norm=lambda x:x.replace('`','').replace('**','')
h=dict(re.findall(r'^- (B-\d+)（[^）]+）：(.+)$',norm(Path('formal_math/HISTORY.md').read_text()),re.M));assert h=={r['id']:norm(r['history_revision']) for r in data if r['history_revision']};print('修订',len(h))
by=collections.defaultdict(list);adm={};ct=collections.Counter();fails=[]
for line in Path('formal_math/sources/admit/candidate/tier1_candidate.jsonl').read_text().splitlines():
 r=json.loads(line);key=r['lesson']+':'+str(r['line']);by[key].append(r);adm[r['id']]=r
@cache
def lines(k):return next(Path('docs/chanlun/text/blog').glob(k+'-*')).read_text().splitlines()
def src(ref):
 k,n=ref.split(':');return lines(k)[int(n)-1]
def check(ref,q,tier,kind,where,id=None):
 ct[kind,tier]+=1
 s=src(ref);k,n=ref.split(':');ls=lines(k)
 if q not in s:fails.append((where,ref,'不连续'));return
 if tier==1:
  rows=by[ref] if id is None else [adm[id]];bodyend=next((j for j,v in enumerate(ls,1) if '↑正文' in v),len(ls)+1)
  if not (int(n)<bodyend and not re.match(r'^\s*[（(](?:娇注|注)[：:]',s) and any(r in by[ref] and q in s[a:b] for r in rows for a,b in r['author_spans'])):fails.append((where,ref,'非作者范围'))
for r in data:
 for c in r['citations']:check(c['cite'],c['quote'],c['tier'],'台账',r['id'],c.get('admit_id'))
qpat=r'\[(\d{3}:\d+)\]「([^」]+)」'
for p in sorted(files):
 if p.suffix!='.lean':continue
 for n,l in enumerate(p.read_text().splitlines(),1):
  if '引文：' in l:assert re.search(qpat,l),(p,n)
  for m in re.finditer(qpat,l):check(*m.groups(),2 if '二级旁证' in l[:m.start()] else 1,'字面层',str(p)+':'+str(n))
print('指定引文',ct,'不通过',fails)
pairs=[(ref,q) for r in rs for ref,q in r['check_verbatim']]
print('清单片段',len(pairs),'失败',[(k,q) for k,q in pairs if q not in src(k)])
def refs(l):
 return [f'{c}:{ln}' for c,ns in re.findall(r'(?<!\d)(\d{3}):(\d+(?:,\d+)*)',l) for ln in ns.split(',') if len(lines(c))>=int(ln)] 
with open('../narr.txt','w') as out,open('../ellipsis.txt','w') as ell:
 for p in sorted(files):
  for n,l in enumerate(p.read_text().splitlines(),1):
   if '引文：' in l or l.lstrip().startswith('quote:'):continue
   ks=refs(l)
   if not ks:continue
   for m in re.finditer(r'“([^”\n]+)”|「([^」\n]+)」|‘([^’\n]+)’',l):
    q=next(x for x in m.groups() if x is not None)
    if not any(q in src(k) for k in ks):
     print(p.name,n,','.join(ks),q,'|',l[max(0,m.start()-45):m.end()+38],file=ell if '…' in q else out)
print('否证组',[(r['id'],r['literal_lean_defs']) for r in data if r['target_audit_status']=='已否证'])
