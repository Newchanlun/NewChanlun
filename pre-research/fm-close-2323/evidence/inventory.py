from pathlib import Path
import re,yaml,collections,subprocess as sp,sys,json
root=Path(__file__).resolve().parents[1]; out=root/'evidence'; fm=root/'work/formal_math'; old=root/'work/r8/formal_math'; repo='/Users/silencehan/Projects/NewChanlun'; head='55337a31d0c7a8e8c32a77a78b2c1ce4126cf8df'
def git(*a):return sp.check_output(['git','-C',repo,*a],text=True)
def pieces(s,pat):return {m[1]:m[0] for m in re.finditer(pat,s,re.M|re.S)}
def y(s):return pieces(s,r'^- id: "(B-\d+)".*?(?=^- id:|\Z)')
def h(s):return pieces(s,r'^- \*\*(B-\d+)\*\*[^\n]*')
def getrev(r,f):return git('show',r+':formal_math/'+f)
def hist(s):return {k:re.split(r'）：|\*\*：',v,maxsplit=1)[-1] for k,v in h(s).items()}
a=yaml.safe_load((fm/'formalization.yaml').read_text()); b=yaml.safe_load((old/'formalization.yaml').read_text())
fqn=r'(?<![A-Za-z0-9_])(?:Chan(?:Dyn|Test|Explore|Challenge)?\.)[A-Za-z0-9_.?]+'
def names(x):return set(re.findall(fqn,' '.join(str(x[k]) for k in ('title','exact_proposition','history_revision'))))
if __name__=='__main__':
 history={}
 for src in (old,fm):
  l=yaml.safe_load((src/'formalization.yaml').read_text()); m=hist((src/'HISTORY.md').read_text()); print(src,len(l),len(m),'原始字符差', [x['id'] for x in l if m.get(x['id'])!=x['history_revision']]); history[src]=m
 log=git('log','--first-parent','--reverse','--format=%h %s','525dc7f3eb^..'+head,'--','formal_math/HISTORY.md','formal_math/formalization.yaml').splitlines()
 changes=collections.defaultdict(list); histchanges=[]
 for row in log:
  sha,sub=row.split(' ',1); prev=sha+'^' if sha!='525dc7f3eb' else 'af2362c01e'
  sets=[]
  for ff,fn in [('formalization.yaml',y),('HISTORY.md',h)]:
   p=fn(getrev(prev,ff)); q=fn(getrev(sha,ff));sets.append([k for k in q if q[k].strip()!=p.get(k,'').strip()])
  pr=re.search(r'\(#(\d+)\)$',sub)[1]
  for k in set(sets[0]+sets[1]):changes[k].append(pr)
  histchanges.append(f"{sha} {sub}；YAML {','.join(sets[0])}；HISTORY {','.join(sets[1])}")
 (out/'沿革.md').write_text('\n\n'.join(histchanges)+'\n')
 print('\n'.join(histchanges))
 lite=set(n for x in a for n in (x['literal_lean_defs'] or []))
 defs=set(); decls=[]
 for p in sorted((fm/'Chan/Audit/Literal').glob('*.lean')):
  assert p.read_bytes()==(old/'Chan/Audit/Literal'/p.name).read_bytes()
  ls=p.read_text().splitlines(); locs=[]
  for i,line in enumerate(ls,1):
   m=re.match(r'^(def|instance|structure|inductive) ([\w.\'?]+)',line)
   if m:
    n='Chan.Audit.Literal.'+m[2];defs.add(n);locs.append(f'{i} {m[1]} {m[2]}')
  decls.append('### '+p.name+'，'+str(len(locs))+' 个源码声明，以下逐项原样入主干\n\n'+'\n'.join(' * '+v for v in locs))
 (out/'声明逐项.md').write_text('\n\n'.join(decls)+'\n')
 print('源码',len(defs),'字段',len(lite),sum(len(x['literal_lean_defs'] or []) for x in a))
 mods=set(v for x in a for v in x['target_modules'] if v.startswith('Chan'))
 prose=set().union(*(names(x) for x in a));print('正文全名',sorted(prose))
 incl={p.relative_to(fm).with_suffix('').as_posix().replace('/','.') for p in fm.glob('Chan*/**/*.lean')}
 locks=json.loads((fm/'statement-lock.json').read_text())
 nss={v for v in prose if v not in locks and any(t.startswith(v+'.') for t in locks) and v not in lite}
 actual=(prose - nss -incl)|lite|defs
 actual|=prose&set(locks)
 imp={v for v in mods|prose if v in incl}|{'Chan.Proofs.SegLandPipeline','ChanTest.DynamicsCrossingWitnesses','ChanTest.CleanSplitWitnesses','ChanTest.SameLevelSearchLeadWitnesses','ChanTest.SegLandCases','Chan.Hypotheses.Dynamics'}
 # 程序文中有省略共同前缀的逐名列表；补上能在锁中按词匹配的短名。
 shortref=set()
 for x in a:
  text=' '.join(str(x[k]) for k in ('exact_proposition','history_revision'))
  words=set(re.findall(r"(?<![A-Za-z0-9_.])[A-Za-z][A-Za-z0-9_']*[?]?(?![A-Za-z0-9_])",text))
  shortref.update(k for k in locks if k.split('.')[-1] in words and not k.startswith('_') and not any(w.startswith('_') for w in k.split('.')) and len(k.split('.')[-1])>3)
 imports='\n'.join('import '+v for v in sorted(imp))+'\n\n'
 for file,st in [('Check.lean', actual),('短名.lean',shortref),('模块.lean',mods)]:
  (out/file).write_text(imports+'\n'.join('#check '+n for n in sorted(st))+'\n')
 (out/'导入.txt').write_text('\n'.join(sorted(imp))+'\n')
 print('模块不存在',sorted(mods-incl),'正文命名空间',nss,'正文检测',len(actual),'补充短名',len(shortref))
 for k in sorted(mods-incl):print(k,','.join(x['id'] for x in a if k in x['target_modules']))
 table=['编号 | 标题（R8 与主干不同时列两者） | 处置/交付/实际/目标 | HISTORY | 主干改动 PR（首项 2451 表示与 R8 有差） | 字段名数',' :--- | :--- | :--- | :--- | :--- | ---:']
 for x,o in zip(a,b):
  k=x['id']; assert k==o['id']; assert all(x[z]==o[z] for z in ['disposition','delivery_state','audit_status','target_audit_status'])
  table.append(' | '.join([k,(o['title']+' → ' if o['title']!=x['title'] else '')+x['title'],' / '.join(str(x[z] or '空') for z in ('disposition','delivery_state','audit_status','target_audit_status')),('双有' if k in history[fm] else '双无'),','.join(changes[k]) or '原样入库',str(len(x['literal_lean_defs'] or []))]))
 (out/'条目对照.md').write_text('\n'.join(table)+'\n')
