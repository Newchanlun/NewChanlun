from gen import *
import hashlib
def mapping(src):
 return {n:(k,stmt(b) if k=='theorem' else b) for priv,k,n,b in decls(src) if not priv}
def equiv(label,a,b):
 assert a.keys()==b.keys(),a.keys()^b.keys()
 for n in a:
  k,v=a[n]
  assert k==b[n][0],n
  assert norm(v)==norm(b[n][1]),(n,v,b[n][1])
 print(label,Counter(k for k,v in a.values()))
h=(D/'orig/Hands.lean').read_text()
equiv('Hands',mapping(h),mapping(lookup['RhythmWitnesses'].read_text()))
c=(D/'orig/Collide.lean').read_text()
a=c.split('end Chan.Defs.Signal.F',1)[0]
b=c[c.index('namespace Collision'):].replace('F.','').replace('N.','Chan.Defs.Signal.')
equiv('Collide',mapping(a)|mapping(b),mapping(lookup['RhythmBlindDraft'].read_text()))
for name,digest in re.findall(r'\| .(Fm\w+\.lean). \| .([a-f0-9]{64}).', (D/'body.md').read_text()):
 actual=hashlib.sha256((pack/name).read_bytes()).hexdigest()
 assert actual==digest
 print(name,digest)
assert lookup['PenTransitionCounterexamples'].read_bytes()==(pack/'Fm2596PenR2Witnesses.lean').read_bytes()
for f in files:
 for i,line in enumerate(f.read_text().splitlines(),1):
  if re.search(r'\b(?:sorry|admit|native_decide|axiom|unsafe|extern|implemented_by|partial|set_option)\b|#eval|decide \+kernel',line): print(f.name,i,line.strip())
base=next(lookup['AltBasics'].parent.glob('RealEndpoints.lean')).parent
axiomlog=(D/'Axioms.log').read_text()
dep=re.findall(r"(?m)^'(Chan[^']*)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",axiomlog)
assert len(dep)==93 and len({n for n,s in dep})==93
all_ax={a.strip() for n,s in dep for a in s.split(',') if a.strip()}
assert all_ax=={'propext','Quot.sound','Classical.choice'}
print('公理',len(dep),all_ax)
print('无依赖',sum(1 for n,s in dep if not s))
frozen=(pack/'Fm15BFrozen.lean').read_text()
for n in ('step','nonzigzag_endpoint_criterion_fails'):
 assert [norm(v) for _,_,t,v in decls(frozen) if t==n]==[norm(v) for _,_,t,v in decls(lookup['AltBasics'].read_text()) if t==n]

