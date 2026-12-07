from pathlib import Path
import re,json
p=Path("Stmts.lean")
ns=[(i,l.split()[1]) for i,l in enumerate(p.read_text().splitlines(),1) if l.startswith('theorem ')]
for f in ('rfl','decide','simp','omega','grind','aesop'):
 ds=[json.loads(l) for l in Path('probe'+f+'.log').read_text().splitlines() if l.startswith('{')]
 errs=[d for d in ds if d['severity']=='error']; used=set()
 for x in errs:
  line=x['pos']['line']
  used.add(next(n for i,n in ns[::-1] if i<=line))
 print(f,len(used),[n for i,n in ns if n not in used])
s=Path('formal_math/Verified.lean').read_text()
assert re.findall(r'^theorem (\S+)',s,re.M)==[n for i,n in ns]
for orig,proof in zip(re.split(r'^theorem ',p.read_text(),flags=re.M)[1:],re.split(r'^theorem ',s,flags=re.M)[1:]):
 assert orig.split(' := by')[0]==proof.split(' := by')[0]
out='import Verified\n' + '\n'.join('#print axioms Chan.Proofs.RhythmTimelineBasics.'+n for _,n in ns)
Path('formal_math/Dependencies.lean').write_text(out)

