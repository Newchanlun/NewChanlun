from pathlib import Path
import re,subprocess as sp,hashlib,difflib,sys
r=Path('/var/tmp/fm-pre-verify-2643-r1/repo'); t=r.parent
g=lambda *a:sp.check_output(['git','-C',str(r),*a])
b='f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d'
print('差分',g('diff','--name-status',b,'HEAD').decode(),g('diff','--numstat',b,'HEAD').decode())
print('patch-id',sp.check_output(['git','patch-id','--stable'],input=g('diff',b,'HEAD')).decode())
print('runner',g('rev-parse',b+':formal_math/verification/runner/run.py').decode())
print('基线与父提交',g('log','--format=%H %P %s','-5','HEAD').decode())
pairs=dict(zip(['CenterBasicsDual','ProxyKernelMacd','ProxyKernelMacdWitnesses','KlineBasicsDelay','KlineBasicsDelayWitnesses','KlineBasicsSettled','KlineBasicsSettledWitnesses'],['Fm20SuppFrozen','Fm40aSuppFrozen','Fm40aSuppWitnesses','Fm30DelayFrozen','Fm30DelayWitnesses','Fm30SettledFrozen','Fm30SettledWitnesses']))
checks={f:h for h,f in [line.split() for line in (t/'frozen/SHA256SUMS').read_text().splitlines()]}
stripdoc=lambda s:re.sub(r'/--.*?-/','',s,flags=re.S)
diff=lambda a,b:list(difflib.unified_diff(a.splitlines(),b.splitlines(),n=0,lineterm=''))
preview=Path(sys.argv[1]).read_text()
for path in g('diff','--name-only',b,'HEAD').decode().splitlines():
 p=r/path; s=p.read_text(); old=(t/'proof'/p.name).read_text()
 f=t/'frozen'/(pairs[p.stem]+'.lean'); frozen=f.read_text()
 assert hashlib.sha256(f.read_bytes()).hexdigest()==checks[f.name]
 changes=[(i+1,a,bb) for i,(a,bb) in enumerate(zip(old.splitlines(),s.splitlines())) if a!=bb]
 assert stripdoc(old)==stripdoc(s)
 for i,a,bb in changes: assert a in preview and bb in preview
 print(p.name,'计数',[len(re.findall('^'+pat+' ',s,re.M)) for pat in ['theorem','(?:noncomputable )?def','private theorem','private def']],'文档行',[i for i,_,_ in changes])
 for x in [r'\b(?:sorry|admit|native_decide|axiom|unsafe|extern|implemented_by|partial|set_option)\b|#eval',r'^(?:(?:public|private) )?import Mathlib$',r'^/-!',r'^\s*(?:(?:public|private) )?(?:abbrev|instance|structure|inductive|class|lemma|opaque|axiom)\b']:
  assert not re.search(x,s,re.M),x
 d=diff(stripdoc(frozen),stripdoc(s))
 if 'Witnesses' in path:print('判例差分','\n'.join(d) or '无')
 else:
  print('冻结独有或入库独有的导入、节、命名空间行：')
  print('\n'.join(x for x in d if re.match('^[+-](?:(?:public |private )?import |@\\[expose|public section|end|namespace |open )',x)))
 cand=re.findall(r'^(?:theorem|def) (\w+)',s,re.M);expect=re.findall(r'^(?:theorem|def) (\w+)',frozen,re.M)
 assert sorted(cand)==sorted(expect)
