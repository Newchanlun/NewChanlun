from 审核注释 import d,repo,toks,files
from pathlib import Path
from collections import defaultdict
refs=sorted(toks)
modules=[f.removeprefix('formal_math/')[:-5].replace('/','.') for f in files]
hist=defaultdict(list)
main=[]
for t in refs:
 if t.endswith('.lean') or t in modules:continue
 if t.startswith(('Audit','R9Tracking.','Closeout2322.')):
    ps=(d/'build/配对').read_text().splitlines()
    matches=[v.split('\t')[0] for v in ps if v.split('\t')[2]==t]
    assert len(matches)==1,(t,matches)
    hist[matches[0]].append(t);continue
 if t[0].isupper():main.append(t)
(d/'现行引用.lean').write_text('\n'.join(['import '+s for s in modules]+['open Chan.Defs Chan.Defs.Base Chan.Defs.Signal Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Path Chan.Defs.Dynamics ChanTest.Closeout2322Regressions']+['#check @'+t for t in main])+'\n')
f=d/'build/原名'; f.mkdir(exist_ok=True); src=d.parent/'fm-pre-verify-2563/build/src'
for path,ts in hist.items():
 p=src/path; (f/p.name).write_text(p.read_text()+'\n'+'\n'.join('#check @'+t for t in ts)+'\n')
(f/'Regression.lean').write_bytes((src/'2322/Regression.lean').read_bytes())
print('现行拼写',len(main),'历史原名',sum(map(len,hist.values())))
(d/'原名核查清单.txt').write_text('\n'.join(p+' '+', '.join(ns) for p,ns in hist.items())+'\n')
