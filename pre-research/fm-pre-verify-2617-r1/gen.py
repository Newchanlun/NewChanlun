from read_decls import *
from collections import Counter
pack=D/'orig/pack/w3-stmts'
lookup={f.stem:f for f in files}
def ns(f):return '.'.join(f.relative_to(W/'formal_math').with_suffix('').parts)
def clean(s):return re.sub(r'/\-[\s\S]*?\-/|(?m:^\s*--[^\n]*)','',s)
def decls(s):
 s=clean(s)
 m=list(re.finditer(r'(?m)^(private )?(theorem|def|inductive) ([\w.?!]+)\b(?=[^\w]|$)|^(private )?(theorem|def|inductive) ([\w.?!]+)',s))
 # 略去按行分组的命令，保留紧接名称的问号。
 for i,t in enumerate(m):
  header=re.match(r'(private )?(theorem|def|inductive) ([\w.?!]+)',s[t.start():])
  block=s[t.start()+header.end():m[i+1].start() if i+1<len(m) else None]
  block=re.split(r'(?m)^(?:end\b|namespace\b|(?:@\[expose\] )?public section|set_option\b|universe\b|variable\b|open\b|section\b)',block)[0].rstrip()
  yield *header.groups(),block
def stmt(block):
 return re.split(r'(?<!let ys)\s+:=',block,maxsplit=1)[0]
def norm(s):return re.sub(r'\s+','',s)
def fqname(prefix,n):return prefix+'.'+n
fin={'AltBasics':['Fm15BFrozen'],'SmallModelSegs':['Fm14BFrozen'],'PenStateMachine':['Fm2596PenFrozen','Fm2596PenR2Frozen'],'PenStateMachineWitnesses':['Fm2596PenWitnesses'],'PenTransitionCounterexamples':['Fm2596PenR2Witnesses'],'RhythmBasics':['Fm2596RhythmFrozen']}
skip={'dir_flip_flip','transition_from_up_forming','transition_from_down_forming','transition_from_up_extending_not_down_forming','transition_from_down_extending_not_up_forming'}
def main():
 pre=['import Lean']+['import '+ns(f) for f in files]+['open Lean Meta Elab Command']
 ax=pre.copy()
 script=pre.copy()
 script.append('''def compareExpected (a b : Name) (body : Bool) : MetaM Unit := do
  let x ← getConstInfo a
  let y ← getConstInfo b
  unless x.levelParams.length == y.levelParams.length do throwError "宇宙参数数目不同 {a}"
  let us := x.levelParams.map Level.param
  unless ← isDefEq x.type (y.instantiateTypeLevelParams us) do throwError "类型不同 {a}"
  if body then
    unless ← isDefEq x.value! (y.instantiateValueLevelParams! us) do throwError "定义体不同 {a}"
  logInfo m!"相同 {a} {body}"''')
 for f in files:
  ds=list(decls(f.read_text()))
  print(f.stem,len(f.read_text().splitlines()),Counter(('private ' if priv else '')+k for priv,k,n,b in ds))
  for priv,k,n,b in ds:
   if k=='theorem' and not priv:ax.append('#print axioms '+ns(f)+'.'+n)
  if f.stem not in fin:continue
  found={}
  for fn in fin[f.stem]:
   source=(pack/(fn+'.lean')).read_text()
   c=clean(source)
   script+=['namespace '+ns(f)]+re.findall(r'(?m)^(?:open |universe |variable ).*$',c)
   actual={n:(k,b) for priv,k,n,b in ds if not priv}
   for priv,k,n,b in decls(source):
    if priv or n in skip:continue
    exp='verify_'+n.replace('.','_')
    assert n not in found
    found[n]=k
    assert actual[n][0]==k,(f,n,k)
    assert norm(stmt(b) if k=='theorem' else b)==norm(stmt(actual[n][1]) if k=='theorem' else actual[n][1]),(f,n)
    script.append(('theorem '+exp+stmt(b)+' := by sorry') if k=='theorem' else ('def '+exp+b))
    script.append('run_cmd liftTermElabM do compareExpected '+chr(96)+ns(f)+'.'+n+' '+chr(96)+ns(f)+'.'+exp+(' true' if k=='def' else ' false'))
   script.append('end '+ns(f))
  assert set(actual)==set(found),(actual.keys()^found.keys())
  print('冻结比对', f.stem, Counter(found.values()))
 ax+=['#check Chan.Proofs.DirectionReadersStructure.dir_flip_flip','#check Chan.Proofs.RealEndpoints.priceDir?_dualSeg','#check Chan.Proofs.RealEndpoints.priceDir?_mapEmb','#check Chan.Proofs.AltBasics.seg_mapEmb_priceDir?']
 (D/'Types.lean').write_text('\n\n'.join(script)+'\n')
 (D/'Axioms.lean').write_text('\n'.join(ax)+'\n')
if __name__=='__main__':main()

