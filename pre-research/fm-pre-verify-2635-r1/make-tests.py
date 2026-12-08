from pathlib import Path
import re
from inspect_local import files, fm, root
for a,b in files():
    s=b.read_text()
    an=a.read_text()
    ns=re.search(r'^namespace (\S+)',s,re.M)[1]
    mod=str(a.relative_to(fm)).removesuffix('.lean').replace('/','.')
    p=r"(?m)^((?:noncomputable )?(?:theorem|def|abbrev)) ([\w'?!]+)"
    names=re.findall(p,s)
    live=[(k,n) for k,n in re.findall(p,an)]
    if a.stem=='CenterBasicsWitnesses':
        assert set(names)-set(live)=={('def','evens')}
    else: assert set(names)==set(live)
    s=s.replace('module\n',f'module\npublic import {mod}\npublic meta import Lean\n',1)
    s=s.replace('namespace '+ns+'\n','namespace '+ns+'\n'+('open Chan.Proofs.CenterBasics (evens)\n' if a.stem=='CenterBasicsWitnesses' else ''),1)
    s=re.sub(p,r'\1 Ref_\2',s)
    s=s.replace('a :: evens t','a :: Ref_evens t')
    cmds=[]
    for k,n in names:
        orig=f'{ns}.{n}'
        if (k,n) not in live: orig='Chan.Proofs.CenterBasics.evens'
        ref=f'{ns}.Ref_{n}'
        qq=chr(96)*2
        cmds.extend(['run_cmd Lean.Elab.Command.liftTermElabM do',
            f'  let orig ← Lean.getConstInfo {qq}{orig}',f'  let ref ← Lean.getConstInfo {qq}{ref}',
            '  unless orig.levelParams.length == ref.levelParams.length do throwError "全称宇宙数量不符"',
            '  unless ← Lean.Meta.isDefEq orig.type (ref.instantiateTypeLevelParams (orig.levelParams.map Lean.mkLevelParam)) do throwError "类型不符"'])
        if k=='theorem': cmds.append(f'#print axioms {orig}')
        elif n!='evens':
            cmds.append(f'example : @{ns}.Ref_{n} = @{orig} := rfl')
    s+='\n'+'\n'.join(cmds)+'\n'
    (fm/f'Audit{a.stem}.lean').write_text(s)

