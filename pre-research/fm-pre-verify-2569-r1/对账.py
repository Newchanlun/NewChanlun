import json, re, subprocess as sp, yaml
from pathlib import Path as P
w=P(__file__).resolve().parent;c=w/'checkout'
def git(*args):return sp.check_output(('git','-C',c,*args))
b='ffa1f20a528b31c8e71a733b2d13e6b1436b5ecb';h='1734b707339e363b973e74fefc54b77cd6653772';a='bc4648a3b8417a684eaa35c8b20e54c47a44a088'
def read(rev,path):return git('show',rev+':'+path)
pr=json.loads((w/'PR.json').read_text())
assert pr['headRefOid']==h and pr['baseRefOid']==b and pr['baseRefName']=='main' and git('merge-base',b,h).decode().strip()==b
files=git('diff','--name-only',b,h).decode().splitlines()
patch=sp.check_output(['git','patch-id','--stable'],input=git('diff',b,h)).decode().split()[0]
assert patch=='b399faef53e40aa1f9fe48dcd2de8246e33ea565'
assert sorted(files)==sorted(f['path'] for f in pr['files']) and len(files)==8
print('头',h,'基',b,'分支 main','补丁',patch,*files,sep='\n')
p='formal_math/statement-lock.json'; old,author,new=(read(v,p) for v in (b,a,h))
assert author==new
ob,nb=map(json.loads,[old,new]); add=nb.keys()-ob.keys(); assert len(ob)==3562 and len(nb)==3564 and len(add)==2
assert all(nb[k]==v for k,v in ob.items())
assert old==b''.join(x for x in new.splitlines(True) if not any(('"'+k+'"').encode() in x for k in add))
print('锁增量', {k:nb[k] for k in sorted(add)})
p=files[0]; x,y=read(b,p),read(h,p)
def clip(blob):
 obj=json.loads(blob); ent=next(e for e in obj['files'] if e['path']=='formal_math/statement-lock.json'); wire=json.dumps(ent,ensure_ascii=False,separators=(',',':')).encode();assert blob.count(wire)==1
 return blob.replace(wire,b'<LOCK>'),ent
xx,ex=clip(x); yy,ey=clip(y);assert xx==yy
print('绑定原件总数',len(json.loads(y)['files']),'锁身份',len(ex['results']),len(ey['results']),'其余字节相同')
prefix='formal_math/Chan/Audit/Literal/'
pen=prefix+'PenAndSegment.lean'; main=read(h,prefix+'MainlinePen.lean')
block=main[main.index('/-- B-7'.encode()):main.index(b'\nend Chan.Audit.Literal')]
assert block in read(a,pen)
for label in [b'module\n\npublic import Chan.Defs.Base.Pen\n',b'@[expose] public section\n\nnamespace Chan.Audit.Literal',b'end Chan.Audit.Literal']:
 assert label in main and label in read(a,pen)
print('新模块独立文件说明为新写；两个声明与各自文档串连续字节相同')
for f in files[2:5]:
 old,new=map(lambda rev:read(rev,f).decode(),[b,h])
 def nodocs(x):return re.sub(r'/--.*?-/', '',x,flags=re.S)
 assert nodocs(old)==nodocs(new)
 quotes=lambda s:[x[x.index('引文：'):] for x in s.splitlines() if '引文：' in x]
 assert quotes(old)==quotes(new)
 print(f,'无文档串以外改动；原引文块不变')
 if f==pen:assert old.split('/--')[0]==new.split('/--')[0]
p='formal_math/formalization.yaml'
ob,nb=[{e['id']:e for e in yaml.safe_load(read(v,p))} for v in (b,h)]
d={k:{f for f in v if v[f]!=ob[k][f]} for k,v in nb.items()}
seven={'B-'+str(n) for n in (2,3,9,23,36,38,42)}
assert all(d[k]=={'audit_status','history_revision'} and ob[k]['audit_status']==None and nb[k]['audit_status']=='已否证' for k in seven)
assert d['B-7']=={'citations','literal_lean_defs','target_modules','history_revision'} and not any(v for k,v in d.items() if k not in seven|{'B-7'})
assert nb['B-7']['target_audit_status']=='已分离' and nb['B-7']['audit_status'] is None
path='formal_math/Chan/Audit/Math/LiteralRefutations.lean';assert read(b,path)==read(h,path)
code=read(b,path).decode();theorems=set(re.findall(r'^theorem (\w+)',code,re.M));names=[]
for k in sorted(seven):
 delta=nb[k]['history_revision'].removeprefix(ob[k]['history_revision']);assert delta!=nb[k]['history_revision']
 refs=re.findall(r'Chan\.Audit\.Math\.LiteralRefutations\.(\w+)',delta);assert set(refs)<=theorems
 print(k,delta);names.extend(refs)
assert len(set(names))==13 and sum(n.startswith('refute_') for n in names)==11
(w/'解析.lean').write_text('import Chan.Audit.Math.LiteralRefutations\nimport Chan.Audit.Literal.MainlinePen\n'+''.join('#check Chan.Audit.Math.LiteralRefutations.'+n+'\n' for n in names)+''.join('#check '+k+'\n' for k in sorted(add)))
hist={}
for l in read(h,'formal_math/HISTORY.md').decode().splitlines():
 m=re.fullmatch(r'- \*\*([A-Z]+-\d+)\*\*（[^）]+）：(.*)',l)
 if m: assert m[1] not in hist;hist[m[1]]=m[2].replace('`','').replace('**','')
assert hist=={k:v['history_revision'].replace('`','').replace('**','') for k,v in nb.items() if v['history_revision']} and len(hist)==35
print('组数',len(nb),'历史',len(hist),'B-7 组字段',nb['B-7']['audit_status'],nb['B-7']['target_audit_status'])
blog=c/'docs/chanlun/text/blog';admit={t['id']:t for l in (c/'formal_math/sources/admit/candidate/tier1_candidate.jsonl').read_text().splitlines() if (t:=json.loads(l))}
for num,ln,i in [('077',40,1199),('091',28,1364),('108',18,None)]:
 lines=next(blog.glob(num+'-*')).read_text().splitlines(); line=lines[ln-1];boundary=next(j for j,l in enumerate(lines,1) if '↑正文' in l)
 assert ln<boundary and not re.match(r'^[(（](?:娇|注)',line)
 if i:
  quote=re.search(r'引文：\['+num+':'+str(ln)+r'\]「([^」]+)」',main.decode())[1]; assert line.startswith(quote) and line in pr['body']
  entry=admit[i];assert (entry['lesson'],entry['line'])==(num,ln) and any(lo==0 and len(quote)<=hi for lo,hi in entry['author_spans'])
  if i==1364:
   assert line[len(quote):].startswith('（娇：') and {'cite':'091:28','tier':1,'source_tag':'[一级正文]','admit_id':1364,'quote':quote} in nb['B-7']['citations']
 else:quote='有效站住分型区间上边沿';assert quote in line
 print('引文',num,ln,'正文分界',boundary,'摘句',quote,'作者跨度',admit[i]['author_spans'] if i else '实读')
print('每个文件的指定引文计数')
pat=r'引文：(?:\[[^\]]+\]\s*)*\[(\d{3}):(\d+)\]「([^「」\n]+)」'
for f in sorted((c/prefix).glob('*.lean')):print(f.name,len(re.findall(pat,f.read_text())))
