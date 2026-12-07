import subprocess,re,yaml
from pathlib import Path
D=Path(__file__).resolve().parent.parent
def show(rev,path):
 return subprocess.check_output(['git','-C',D/'src','show',rev+':formal_math/'+path]).decode()
p=D/'logs/正文.md'; body=p.read_text()
r1='6b19dd4d8bb432b02abfa7053a1b18d7db622b29'
fix='a46835fd1c32543edf413a8ffe22dc9d75278e71'
base='5a6ab76810cb223acaecc37c12d44b7bb241a74c'
head='07bb4f3625bdc26ca203907bee1cf10d6601a79a'
ss=re.findall(r'^     ```text\n     (.+)\n     ```$',body,re.M)
assert len(ss)==20
for path in ('formalization.yaml','HISTORY.md'):
 s=show(r1,path); t=show(head,path)
 for j,(a,b) in enumerate(zip(ss[::2],ss[1::2]),1):
  n=5 if j==10 else 1
  print(path,j,s.count(a),t.count(b))
  assert s.count(a)==t.count(b)==n
  s=s.replace(a,b)
 assert s==t==show(fix,path)
def read(rev):
 rows=yaml.safe_load(show(rev,'formalization.yaml'))
 hist=dict(re.findall(r'^- \*\*(B-\d+)\*\*（[^）]+）：(.+)$',show(rev,'HISTORY.md'),re.M))
 norm=lambda s:s.replace('`','').replace('**','')
 assert {r['id']:norm(r['history_revision']) for r in rows if r.get('history_revision')}=={k:norm(v) for k,v in hist.items()}
 assert len(hist)==35 and len(rows)==46
 return {r['id']:r for r in rows}
h=read(head)
for rev in (r1,base):
 a=read(rev)
 assert a.keys()==h.keys()
 changes=[(k,f) for k in a for f in a[k].keys()|h[k].keys() if a[k].get(f)!=h[k].get(f)]
 print(rev,changes)
 assert changes==[('B-'+str(i),'history_revision') for i in (1,4,11,18)]
author_parts=re.findall(r'^```text\n(.+)\n```$',body,re.M)
assert len(author_parts)==14
parts=[]
for j in (5,7,9,11,13):
 part=author_parts[j].split('依 #2296 封闸',1)[1]
 for a,b in zip(ss[::2],ss[1::2]):
  part=part.replace(a,b)
 assert any(part in row.get('history_revision','') for row in h.values())
 parts.append(part)
fqs=sorted(set(re.findall(r'(?:ChanTest|Chan)(?:\.[A-Za-z0-9_?]+)+',' '.join(parts))))
prior=(D.parent/'fm-pre-verify-2601-r1/scripts/Names.lean').read_text()
imports=prior.split('#check')[0]
extra=prior[prior.index('open Chan.Defs.Signal'):]
(D/'scripts/Names.lean').write_text(imports+''.join('#check @'+x+'\n' for x in fqs)+extra+'\nopen Chan.Defs.Center in\n#check @firstShapeIndex?\nopen Chan.Defs.Center in\n#check @thirdAt\nopen Chan.Defs.Center in\n#check @thirdShapeAt\nopen Chan.Defs.Dynamics.DivGeometry in\n#check @confirmedCase?\nopen Chan.Proofs.CanonicalTower in\n#check @run_of_localCanonical\nopen Chan.Proofs.CanonicalTower in\n#check @sameCuts_of_localCanonical\nopen Chan.Proofs.DivergenceLimitsInternalBranch in\n#check @confirmedCaseWith\n')
print('新补记全限定名',len(fqs))
