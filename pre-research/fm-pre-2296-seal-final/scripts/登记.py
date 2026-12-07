from pathlib import Path
import difflib, re, subprocess
from collections import defaultdict
BASE='4f151271be6c716cac7cea797d02f02b5a54b4cd'
HEAD='dacdab9ead1f96e4abd55bf39a8cc9207fd17d37'
def lines(c,path):
    return subprocess.check_output(['git','-C','checkout','show',c+':formal_math/'+path]).decode().splitlines()
def norm(s):
    return s.replace('**','').replace('`','')
spans=defaultdict(dict)
for file in ('HISTORY.md','formalization.yaml'):
    a,z=lines(BASE,file),lines(HEAD,file)
    assert len(a)==len(z)
    for i,(old,new) in enumerate(zip(a,z),1):
        if old==new: continue
        if file=='HISTORY.md':
            b=re.match(r'- \*\*(B-\d+)\*\*',new)[1]
            bpos=str(b)
        else:
            bpos=next(k for k,v in spans.items() if norm(new.split('history_revision: "',1)[1][:-1]) in v['HISTORY.md'][2])
        spans[bpos][file]=(i,norm(old),norm(new))
for k,pair in spans.items():
    i,o,n=pair['formalization.yaml']
    j,om,nm=pair['HISTORY.md']
    o=o.split('history_revision: "',1)[1][:-1]
    n=n.split('history_revision: "',1)[1][:-1]
    assert om.endswith(o) and nm.endswith(n)
    assert om[:-len(o)]==nm[:-len(n)]
    print(f'{k}　HISTORY.md:{j}　formalization.yaml:{i}　两表正文变化相同')
    old,new = [re.findall(r'[^。]+(?:。|$)', txt) for txt in (o,n)]
    for op,lo,hi,lj,hj in difflib.SequenceMatcher(None,old,new,autojunk=False).get_opcodes():
        if op=='equal': continue
        for v in old[lo:hi]: print('旧：'+v)
        for v in new[lj:hj]: print('新：'+v)
    print()
assert set(spans)=={'B-1','B-4','B-10','B-11','B-18','B-21'}
