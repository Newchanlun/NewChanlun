from inventory import *
from collections import defaultdict,Counter
from functools import cache
blog=fm.parent/'docs/chanlun/text/blog'; source={p.name[:3]:p.read_text().splitlines() for p in blog.glob('[0-9][0-9][0-9]*.md')}
adm=[json.loads(l) for l in (fm/'sources/admit/candidate/tier1_candidate.jsonl').read_text().splitlines()]
ix=defaultdict(list)
for r in adm:ix[r['lesson']+':'+str(r['line'])].append(r)
def target(ref):
 k,i=ref.split(':');return source.get(k,[''])[int(i)-1] if 1<=int(i)<=len(source.get(k,[])) else ''
def boundary(ref):
 ls=source[ref[:3]];return next((n for n,l in enumerate(ls,1) if '↑正文' in l),None)
rows=[]; mismatch=[]; twos=defaultdict(list)
def check(p,n,k,ref,t,q,aid=None):
 s=target(ref); j=s.find(q); b=boundary(ref)
 auth=any((aid==r['id'] or aid is None) and any(a<=j and j+len(q)<=e for a,e in r['author_spans']) for r in ix[ref]);note=[m.span() for m in re.finditer(r'[（(](?:(?:娇|嬌|编者|整理者|编|作者)?[注註按]|按语|娇|嬌)[：:].*?(?:[）)]|$)',s)]
 bad=[]
 if not q or j<0:bad.append('逐字不合')
 if t==1 and not auth:bad.append('不在准入作者区间')
 if t==1 and b and int(ref.split(':')[1])>=b:bad.append('正文界外')
 if any(j<e and j+len(q)>a for a,e in note):bad.append('与注重叠')
 if t==2:twos[ref].append((k,q))
 row=(p,n,k,ref,t,aid,q,j,b,auth,'；'.join(bad));rows.append(row)
 if bad:mismatch.append(row)
def allformal(base):
 ypath=base/'formalization.yaml'; lines=ypath.read_text().splitlines(); group=''; idx=-1
 data={x['id']:x for x in yaml.safe_load(ypath.read_text())}
 for n,l in enumerate(lines,1):
  if l.startswith('- id:'):group=yaml.safe_load(l)[0]['id'];idx=-1
  if l.startswith('    - cite:'):
   idx+=1;c=data[group]['citations'][idx];assert c['source_tag']==('[一级正文]' if c['tier']==1 else '[二级旁证]');check(ypath.name,n,group,c['cite'],c['tier'],c['quote'],c['admit_id'])
 for p in sorted((base/'Chan/Audit/Literal').glob('*.lean')):
  for n,l in enumerate(p.read_text().splitlines(),1):
   for m in re.finditer(r'(?:\[二级旁证\]\s*)?\[(\d{3}:\d+)\]\s*「(.*?)」',l):check(p.name,n,'',m[1],2 if '二级旁证' in m[0] else 1,m[2])
def prosefiles():
 return [fm/'formalization.yaml',fm/'HISTORY.md',*sorted((fm/'Chan/Audit/Literal').glob('*.lean'))]
if __name__=='__main__':
 allformal(fm);print('主干',Counter(('YAML' if r[0].endswith('yaml') else 'Lean',r[4]) for r in rows),'告警',mismatch)
 (out/'逐条引文.txt').write_text('\n'.join('\t'.join(map(str,r)) for r in rows)+'\n')
 ll=[]
 for ref,items in sorted(twos.items()):
  n=int(ref.split(':')[1]);ss=source[ref[:3]];q='／'.join(sorted(set(z for k,z in items)))
  ll.append(f'{ref} 界{boundary(ref)} {",".join(sorted(set(k for k,z in items)))} 摘：{q}\n上下文：'+' / '.join(z for z in ss[max(0,n-12):n+2] if z)[:1200])
 (out/'旁证语境.txt').write_text('\n\n'.join(ll)+'\n')
 rlines=[]; pquotes=[];unique=set()
 for p in prosefiles():
  for n,l in enumerate(p.read_text().splitlines(),1):
   if l.startswith(('    - cite:', '      quote:')):continue
   # 单列指针，剥离已核过的 Lean 引文对。年月/时分不是课行。
   l=re.sub(r'(?:\[二级旁证\]\s*)?\[\d{3}:\d+\]\s*「.*?」','',l)
   pat=r'(?<![\w\u0030-\u0039])' if False else r'(?<![0-9])'
   rr=list(re.finditer(pat+r'(\d{3}):(\d+(?:(?:[,、]|[–~至-])\d+(?![0-9:]))*)',l))
   for m in rr:
    raw=m[2];nums=list(map(int,re.findall(r'\d+',raw)))
    if len(nums)==2 and re.search('[–~至-]',raw):nums=list(range(nums[0],nums[1]+1))
    for i in nums:
     ref=m[1]+':'+str(i);t=target(ref);rlines.append((p.name,n,ref,'有' if t else '无'));unique.add(ref)
    tail=l[m.end():]; pair=re.match(r'[`\]）) ]*(?:原文|正文|答疑|中)?(?:写道|写|称|的|所称|宣称|强调|说|指出)?[：: ]*[「“]([^」”]+)[」”]',tail)
    if pair:
     z=pair[1]; good=any(z in target(m[1]+':'+str(i)) for i in nums)
     pquotes.append((p.name,n,m[0],z,good))
 (out/'叙述引据.txt').write_text('\n'.join('\t'.join(map(str,r)) for r in rlines)+'\n')
 (out/'叙述紧邻摘句.txt').write_text('\n'.join('\t'.join(map(str,r)) for r in pquotes)+'\n')
 print('散文引用',len(rlines),len(unique),'空或无地址',[r for r in rlines if r[3]=='无'],'相邻摘句',len(pquotes),'不一致',*[r for r in pquotes if not r[-1]],sep='\n')
