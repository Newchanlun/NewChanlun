from pathlib import Path
import sys,re,yaml,subprocess as sp,collections as co,json
out=Path(__file__).resolve().parent
git=lambda *a:sp.check_output(['git',*a])
prev='e956ca00';fix='b28c21a6';base='285b25ac';head='396e3232';old='dbb91e0d'
yp='formal_math/formalization.yaml';hp='formal_math/HISTORY.md'
blob=lambda r,p:git('show',r+':'+p)
txt=lambda r,p:blob(r,p).decode()
def data(r):return yaml.safe_load(blob(r,yp))
review=(out/'first-review.md').read_text().split('### 完整替换清单')[1]
sub={}
for group,orig,repl in re.findall(r'\*\*\d+\. B-(\d+)，history_revision:\d+\*\*\n.*?原句：([^\n]+)\n\n替换：([^\n]+)',review,re.S):
 sub[int(group)]=(orig,repl)
assert sorted(sub)==[4,11,12,14,17,18,20,41]
p,f,b,h=map(data,[prev,fix,base,head])
def diff(x,y):
 assert len(x)==len(y)==46
 changed=co.defaultdict(list)
 for n,(v,w) in enumerate(zip(x,y),1):
  assert v['id']==w['id']=='B-'+str(n) and list(v)==list(w)
  for k in v:
   if v[k]!=w[k]:changed[k].append(n)
 return dict(changed)
assert diff(p,f)=={'history_revision':sorted(sub)}
c=diff(b,h)
seq=[1,4,5,7,8,11,12,13,14,15,16,18,19,20,21,24,25,26,28,29,31,32]
assert c=={'audit_status':seq,'history_revision':sorted(seq+[6,9,10,17,22,37,41,43,44,45]),'exact_proposition':[16]}
print('本轮基线至头：',c)
for n in seq:assert b[n-1]['audit_status'] is None and h[n-1]['audit_status']=='已分离'
raw=txt(prev,yp)
lines={}
for g,(orig,repl) in sub.items():
 assert p[g-1]['history_revision'].count(orig)==1 and raw.count(orig)==1,(g,orig)
 assert p[g-1]['history_revision'].replace(orig,repl)==f[g-1]['history_revision'],g
 raw=raw.replace(orig,repl)
 lines[g]=next(i for i,s in enumerate(txt(head,yp).splitlines(),1) if repl in s)
 print('逐字相同',g,lines[g],repl)
assert raw.encode()==blob(fix,yp)==blob(head,yp)
oldhist=txt(prev,hp);newhist=txt(head,hp)
orig,txt9=review.split('**9. HISTORY.md:40')[1].split('**10. PR 正文')[0].split('原句：')[1].strip().split('\n\n替换：')
batch,items=txt9.split('\n\n')
items=items.splitlines()
assert oldhist.count(orig)==1 and newhist.count(batch)==1 and newhist.splitlines()[4]==batch
def ids(rows):return [int(re.match(r'^- \*\*B-(\d+)\*\*',x)[1]) for x in rows]
def groups(text):return [x for x in text.splitlines(keepends=True) if re.match(r'^- \*\*B-\d+\*\*',x)]
prerows=groups(oldhist);postrows=groups(newhist)
expected=[i for i,x in enumerate(h,1) if x['history_revision'] is not None]
assert ids(postrows)==expected==sorted(set(expected)) and len(expected)==40
assert len(prerows)==35 and ids(items)==[25,41,43,44,45]
stripnew=newhist.replace(batch+'\n\n','')
for row in items:
 assert stripnew.count(row+'\n')==1
 stripnew=stripnew.replace(row+'\n','')
assert stripnew==oldhist.replace(orig+'\n','')==txt(base,hp)
assert prerows==[x for x in postrows if x.rstrip('\n') not in items]
print('历史逐组：',expected)
actual={s:[i for i,x in enumerate(h,1) if x['audit_status']==s] for s in (None,'已分离','已否证','不可证伪','判例记录')}
assert actual=={None:[6,10,17,22,27,30,37,39,40,46],'已分离':seq,'已否证':[2,3,9,23,36,38,42],'不可证伪':[33,34,35,43,45],'判例记录':[41,44]}
print('全部状态：',actual)
for n in [2636,2637]:
 merge=json.loads((out/f'pr{n}.log').read_text())['mergeCommit']['oid']
 assert merge in batch
rx=r'(?<![a-zA-Z0-9_])\d{3}[:：]\d+(?:[,，、]\d+)*|第\s*\d+\s*课(?:正文第\s*\d+\s*行)?'
refs=lambda s:co.Counter(re.findall(rx,s or ''))
for x,y in zip(b,h):
 assert x['citations']==y['citations']
 for k in c:
  assert refs(x[k])==refs(y[k]),(x['id'],k)
print('逐组逐字段课号与课行号相同，citations 数组相同。')
for g in (4,11):
 assert refs(p[g-1]['history_revision'])-refs(f[g-1]['history_revision'])=={'第 54 课':1}
assert not re.search(rx,batch+'\n'.join(items))
(out/'sentences.json').write_text(json.dumps({g:{'line':lines[g],'new':s[1]} for g,s in sub.items()},ensure_ascii=False,indent=2)+'\n')
for a,z in [(old,base),(base,head)]:
 print(a,z,git('diff','--name-only',a,z).decode().splitlines())
assert not set(git('diff','--name-only',old,base).splitlines()) & set(git('diff','--name-only',base,head).splitlines())
