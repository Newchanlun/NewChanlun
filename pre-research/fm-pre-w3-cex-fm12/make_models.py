from itertools import combinations, combinations_with_replacement
from pathlib import Path
d=Path(__file__).resolve().parent
out=['module','public import FiniteBase','@[expose] public section','namespace FM12','open Chan.Defs.Order Chan.Defs.Path']
def fn(t):
    return '(fun i => match i.val with ' + ' '.join(f'| {j} => {v}' for j,v in enumerate(t[:-1])) + ' | _ => '+str(t[-1])+')'
for k in range(1,5):
    for mode in ('q','f'):
        cod = k + (mode=='f')
        ts = (combinations if mode=='f' else combinations_with_replacement)(range(cod),k)
        xs=[]
        ty=f'OrderEmb (Fin {k}) (Fin {cod})' if mode=='f' else f'Quantizer (Fin {k}) (Fin {cod})'
        for j,t in enumerate(ts):
            name=f'{mode}{k}_{j}'
            expr=f'⟨{fn(t)}, by decide⟩' if mode=='f' else f'mkQ {fn(t)} (by decide)'
            out.append(f'def {name} : {ty} := {expr}')
            xs.append(name)
        out.append(f'def {mode}{k} : List ({ty}) := ['+', '.join(xs)+']')
out.append('end FM12')
(d/'MapModels.lean').write_text('\n'.join(out)+'\n')

