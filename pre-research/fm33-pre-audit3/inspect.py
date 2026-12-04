from pathlib import Path
import re,hashlib
root=Path('NEW4'); prev=Path('../fm33-pre-absorb-b/NEW4'); auth=Path('../fm33-pre-absorb-c')
orig=Path('../2296-new4/NEW4/Chan/Defs')
mods=['ChanExplore/'+x for x in ['AbsorbProof','AbsorbBProof','AbsorbBStable','AbsorbBStableTies']]+['ChanTest/'+x for x in ['AbsorbBoundary','AbsorbBWitness','AbsorbRegression']]
def decls(p):
 if not p.exists(): return {}
 s=p.read_text()
 ns=re.search(r'^namespace (.*)$',s,re.M)[1]
 return {ns+'.'+m[1]:m[0].strip() for m in re.finditer(r'^theorem (\w+)\b.*?(?= :=(?: by\b|\s*\n))',s,re.M|re.S)}
names=[]
with open('logs/theorems.tsv','w') as out:
 for mod in mods:
  new=decls(root/(mod+'.lean')); old=decls(prev/(mod+'.lean'))
  print(mod,'current',len(new),'baseline',len(old),'shared unchanged statement',sum(v==old.get(k) for k,v in new.items()),'new name',len(set(new)-set(old)))
  for k,v in new.items(): print(mod,k,'same' if v==old.get(k) else 'changed' if k in old else 'new',sep='\t',file=out)
  for k in set(old)-set(new): print('removed',k)
  names+=list(new)
our=['import '+m.replace('/','.') for m in mods]+['#print axioms '+n for n in names]
Path('tmp/Axioms.lean').write_text('\n'.join(our)+'\n')
assert len(names)==len(set(names))
author=re.findall(r"^'([^']+)'", (auth/'AXIOMS.log').read_text(),re.M)
print('Unique public names in named modules:',len(names),'missing/extra vs author log:',set(names)-set(author),set(author)-set(names))
print('Whole NEW4 text declares public theorem lines:',sum(len(re.findall(r'^theorem ',p.read_text(),re.M)) for p in root.glob('**/*.lean') if '.lake' not in p.parts))
for base,tag in [(orig,'reference'),(auth/'NEW4/Chan/Defs','candidate')]:
 files=sorted(p.relative_to(base) for p in base.rglob('*') if p.is_file())
 Path('logs/'+tag+'.sha256').write_text(''.join(hashlib.sha256((base/p).read_bytes()).hexdigest()+'  '+str(p)+'\n' for p in files))
 print('Defs',tag,len(files))
direct=[p.relative_to(orig) for p in orig.rglob('*') if p.is_file()]
print('Direct byte inequality:',[str(p) for p in direct if (orig/p).read_bytes()!=(auth/'NEW4/Chan/Defs'/p).read_bytes()])
print('Exact manifest equal:',Path('logs/reference.sha256').read_bytes()==Path('logs/candidate.sha256').read_bytes())
