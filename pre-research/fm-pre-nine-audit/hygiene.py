from pathlib import Path
import subprocess, hashlib, re
A=Path(__file__).resolve().parent; D=A.parent
def manifest(p):
 return ''.join(f'{hashlib.sha256(f.read_bytes()).hexdigest()}  {f.relative_to(p)}\n' for f in sorted((p/'Chan/Defs').rglob('*')) if f.is_file())
orig=manifest(D/'2296-new4/NEW4'); (A/'defs-baseline.sha256').write_text(orig)
for tag,mods in [('nine',['Nine','NineK6']),('regroup',['Regroup','RegroupLaws','Trichotomy'])]:
 t=D/f'fm-pre-{tag}'; w=A/f'build/{tag}/NEW4'; mf=manifest(t/'NEW4'); clone=manifest(w); (A/(tag+'-defs.sha256')).write_text(mf)
 print(tag,'definitions',len(mf.splitlines()),'exact originals',orig==mf==clone)
 files=sorted([f for f in t.rglob('*.lean') if '.lake' not in f.parts])
 pattern=r'\b(?:sorryAx|sorry|axiom|native_decide|partial|unsafe|implemented_by|extern|opaque)\b|\bdecide\s*\+kernel\b'
 hits=[f'{f.relative_to(t)}:{i}: {line.strip()}' for f in files for i,line in enumerate(f.read_text().splitlines(),1) if re.search(pattern,line)]
 print(tag,'whole first-party Lean sources (incl verification and axiom drivers)',len(files),'text hits',len(hits)); print('\n'.join(hits))
 p=A/(tag+'-public.lean'); src=''; allnames=[]; count=[]
 for m in mods:
  src+=f'import ChanExplore.{m}\n'
  body=(t/'NEW4/ChanExplore'/(m+'.lean')).read_text(); ns=re.search(r'^namespace (\S+)',body,re.M)[1]
  names=[ns+'.'+n for n in re.findall(r'^(?:theorem|lemma)\s+(\S+)',body,re.M)]
  count.append((m,len(names)));allnames+=names
 src+='\n'+''.join('#print axioms '+k+'\n' for k in allnames);p.write_text(src)
 result=subprocess.run(['lake','env','lean',str(p)],cwd=w,text=True,capture_output=True,check=True)
 (A/(tag+'-axioms.log')).write_text(result.stdout+result.stderr)
 printed=re.findall(r"'([^']+)' (?:depends on axioms|does not depend on any axioms)",result.stdout); ax=set()
 for a in re.findall(r'depends on axioms: \[([^\]]+)\]',result.stdout): ax.update(x.strip() for x in a.split(','))
 print(tag,count,len(allnames),'print results',len(printed),'exact names',set(printed)==set(allnames),'axioms',sorted(ax))
 sourceNames=set(re.findall(r'#print axioms (\S+)',(t/'AuditAxioms.lean').read_text()))
 print('author #print inventory difference',sourceNames.symmetric_difference(allnames))
 sample=t/('samples.txt' if tag=='nine' else 'samples_regroup.txt')
 res=subprocess.run(['lake','env','lean','--run',str(t/'verify_samples.lean'),str(sample)],cwd=w,text=True,capture_output=True,check=True)
 print('sample replay',res.stdout.strip())
