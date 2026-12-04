from pathlib import Path
import hashlib,re
here=Path(__file__).resolve().parent
src=here.parent/'fm-pre-splitnine'
defs_roots=[here.parent/'2296-new4'/'NEW4'/'Chan'/'Defs',src/'NEW4'/'Chan'/'Defs',here/'NEW4'/'Chan'/'Defs']
maps=[]
for r,tag in zip(defs_roots,['original','subject','clone']):
    files={p.relative_to(r):p.read_bytes() for p in sorted(r.rglob('*')) if p.is_file()}
    maps.append(files)
    (here/f'defs-{tag}.sha256').write_text(''.join(f'{hashlib.sha256(b).hexdigest()}  {k}\n' for k,b in files.items()))
print('Defs files per tree',*[len(m) for m in maps],'relative names + bytes equal:',maps[0]==maps[1]==maps[2])
assert maps[0]==maps[1]==maps[2]
pattern=r'\b(?:sorryAx|sorry|axiom|native_decide|partial|unsafe|implemented_by|extern|opaque)\b|\bdecide\s+\+kernel\b'
targetNames=['SplitNine.lean','SplitNineLaws.lean']
# Preserve line numbers while removing nested block/line comments and strings for declaration inventory.
def strip(src):
    idx=level=0; out=[]; string=False
    while idx<len(src):
        c=src[idx]; pair=src[idx:idx+2]
        if not level and not string and pair=='--':
            end=src.find('\n',idx);end=end if end>=0 else len(src)
            out.append(' '*(end-idx));idx=end;continue
        if not string and pair=='/-':level+=1;out.append('  ');idx+=2;continue
        if level and pair=='-/':level-=1;out.append('  ');idx+=2;continue
        if not level and c=='"':string=not string;out.append(' ');idx+=1;continue
        if string and c=='\\' and idx+1<len(src):out.append('  ');idx+=2;continue
        out.append(c if (not string and not level) or c=='\n' else ' ');idx+=1
    return ''.join(out)
texts=sorted(p for p in src.rglob('*') if '.lake' not in p.parts and p.is_file() and p.suffix in {'.lean','.md','.cpp','.log','.txt','.toml','.json','.sha256','.diff'})
# .lake is intentionally excluded from both text and declaration scopes.
def scan(files,out,clean=False):
    lines=[]
    for p in files:
        raw=p.read_text();s=strip(raw) if clean else raw
        for m in re.finditer(pattern,s):
            n=s.count('\n',0,m.start())+1
            lines.append(f'{p.relative_to(src)}:{n} {m.group().strip()}')
    (here/out).write_text('\n'.join(lines)+('\n' if lines else ''))
    return lines
raw=scan(texts,'TEXT-HITS.log')
lean=[p for p in texts if p.suffix=='.lean']
hits=scan(lean,'LEAN-CODE-HITS.log',True)
target=[p for p in lean if p.name in targetNames]
newHits=scan(target,'NEW-CODE-HITS.log',True)
print('source/aux/report/log texts:',len(texts),'raw occurrences:',len(raw),'Lean sources:',len(lean),'code hits:',len(hits),'new source code hits:',len(newHits))
pub=[];lines=[]
for p in target:
    s=strip(p.read_text())
    names=re.findall(r'^\s*(?:(?:public|protected|noncomputable)\s+)*(?:theorem|lemma)\s+(\w+)',s,re.M)
    print(p.name,'public theorem/lemma:',len(names))
    pub.extend(names)
    for name in names:
        n=next(n for n,l in enumerate(s.splitlines(),1) if re.search(r'\b(?:theorem|lemma)\s+'+name+r'\b',l))
        lines.append(f'{p.relative_to(src)}:{n} {name}')
(here/'PUBLIC.log').write_text('\n'.join(lines)+'\n')
(here/'Axioms.lean').write_text('import ChanExplore.SplitNineLaws\nopen ChanExplore.SplitNine\n' + ''.join(f'#print axioms {name}\n' for name in pub))
al=re.findall(r'^#print axioms (\w+)',(src/'AuditAxioms.lean').read_text(),re.M)
print('declarations vs author query list:',len(pub),len(set(pub)),len(al),set(pub)==set(al))
assert len(pub)==len(set(pub))==len(al) and set(pub)==set(al)
