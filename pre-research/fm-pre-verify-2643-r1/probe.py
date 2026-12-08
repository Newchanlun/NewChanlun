from pathlib import Path
import re,sys
t=Path('/var/tmp/fm-pre-verify-2643-r1')
out=Path(sys.argv[1])
a=['import Lean']+['import '+m for m in (t/'modules').read_text().splitlines()]
a+=['''open Lean Elab Command Meta in
elab "#compareFrozen " x:ident y:ident : command => liftTermElabM do
  let a ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo x)
  let b ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo y)
  unless a.levelParams.length == b.levelParams.length do throwError "宇宙数不同"
  let levels := a.levelParams.map Level.param
  let bt := b.type.instantiateLevelParams b.levelParams levels
  unless ← isDefEq a.type bt do throwError "类型不同：{a.name}"
  if let .defnInfo ai := a then
    let .defnInfo bi := b | throwError "不是定义"
    unless ← isDefEq ai.value (bi.value.instantiateLevelParams b.levelParams levels) do
      throwError "定义体不同：{a.name}"
  logInfo m!"一致：{a.name}"
''']
for f in sorted((t/'frozen').glob('*.lean')):
 s=re.sub(r'/--.*?-/','',f.read_text(),flags=re.S)
 ns=re.search(r'^namespace (\S+)',s,re.M)[1]
 a+=['namespace '+ns]+re.findall(r'^open .*|^variable .*',s,re.M)
 for m in re.finditer(r'^(theorem|def) (\w+)(.*?)(?=\n(?:\S|\n*\Z)|\Z)',s,re.M|re.S):
  k,n,rest=m.groups()
  if k=='theorem':
   rest=rest.rsplit(':= by',1)[0].rstrip()
   a+=['axiom check_'+n+rest]
  else: a+=['def check_'+n+rest]
  a+=['#compareFrozen '+n+' check_'+n]
  if k=='theorem': a+=['#print axioms '+n]
 a+=['end '+ns]
a+=['#check Chan.Proofs.KlineBasics.klineNormalize_dropLast_prefix','#check Chan.Proofs.KlineBasics.klineNormalize_length_mono']
(out/'FrozenCheck.lean').write_text('\n'.join(a)+'\n')
