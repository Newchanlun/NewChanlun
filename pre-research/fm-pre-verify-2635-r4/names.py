from collections import Counter
from pathlib import Path
import re
from git_check import paths, VB, B, H
from lean_source import strip_comments

def module(path):
    return path.removeprefix('formal_math/').removesuffix('.lean').replace('/','.')

def inspect(ps):
    names=set(); spaces=set(); kinds=Counter()
    for path in ps:
        scopes=[]
        own=module(path)
        for i,line in enumerate(strip_comments(Path(path).read_text()).splitlines(),1):
            line=line.rstrip()
            if not line: continue
            if line.startswith('namespace '):
                ns=line.split()[1]
                assert ns==own, (path,i,ns)
                assert not any(scopes)
                scopes.append(ns)
                spaces.add(ns)
            elif line in ('@[expose] public section','public section'):
                scopes.append('')
            elif line.startswith('end ') or line=='end':
                closed=scopes.pop()
                if line.startswith('end '): assert line[4:]==closed
            else:
                m=re.match(r'^(?:noncomputable\s+)?(def|theorem|abbrev|inductive)\s+([^\s:({\[]+)',line)
                if m:
                    k,name=m.groups()
                    assert re.fullmatch(r"[\w'?!]+",name), (path,i,name)
                    ns='.'.join(s for s in scopes if s)
                    assert ns, (path,i)
                    assert ns+'.'+name not in names
                    names.add(ns+'.'+name); kinds[k]+=1
                elif line.startswith(('private ','public import ','import ','open ','variable ','module','@[expose] public section','public section')) or line[0].isspace():
                    pass
                else:
                    raise ValueError((path,i,line))
        print(own)
    print("namespaces",len(spaces),"explicit top-level public",dict(kinds),len(names))
    return spaces,names

ours=paths(B,H); incoming=paths(VB,B)
os,on=inspect(ours); ins,inn=inspect(incoming)
print("namespace overlap",sorted(os&ins),"declaration overlap",sorted(on&inn))
assert not (os&ins or on&inn)

roots={'Chan','ChanDyn','ChanTest','ChanChallenge','ChanExplore'}
edges={}
for path in Path('formal_math').glob('**/*.lean'):
    mod=module(path.as_posix())
    if mod.split('.')[0] not in roots: continue
    src=strip_comments(path.read_text())
    imports=set()
    for line in src.splitlines():
        if re.match(r'^\s*(?:(?:public|meta|private|all)\s+)*import\s',line):
            imports.update(line.split('import ',1)[1].split())
    edges[mod]={m for m in imports if m.split('.')[0] in roots}
for s, deps in edges.items(): assert deps<=edges.keys(),(s,deps-edges.keys())
assert len(edges)==180
for label,srcs,targets in [('PR to audit',os,ins),('audit to PR',ins,os)]:
    direct=set().union(*(edges[s] for s in srcs))
    seen=set(); todo=list(srcs)
    while todo:
        s=todo.pop()
        if s not in seen:
            seen.add(s); todo.extend(edges[s])
    print(label,"direct cross-imports",sorted(direct&targets),"reachable targets", sorted(seen&targets))
    assert not (seen&targets)
