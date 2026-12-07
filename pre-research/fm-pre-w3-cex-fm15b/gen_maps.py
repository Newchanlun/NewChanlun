from pathlib import Path
from itertools import combinations
s='import AuditBase\nopen Chan.Defs.Path\nnamespace FM\n'
for k in range(1,5):
 for l in range(k,5):
  names=[]
  for j,im in enumerate(combinations(range(l),k)):
   name=f'emb_{k}_{l}_{j}'
   fn=''.join(f'if i.val = {t} then {v} else ' for t,v in enumerate(im[:-1]))+str(im[-1])
   s+=f'def {name} : OrderEmb (Fin {k}) (Fin {l}) := ⟨fun i => {fn}, by decide⟩\n'
   names.append(name)
  s+=f'def fs{k}{l} := ['+', '.join(names)+']\n'
Path('AllMaps.lean').write_text(s+'end FM\n')
s='import SegmentCheck\nimport AllMaps\nopen FM\n#eval emit "固定" fixed\n'
for k in range(1,5):
 s+=f'#eval emit "单段{k}" (segment {k})\n'
 for l in range(k,5):
  s+=f'#eval emit "映射{k}{l}" (maps fs{k}{l})\n'
  for m in range(l,5):
   s+=f'#eval emit "复合{k}{l}{m}" (comps fs{k}{l} fs{l}{m})\n'
Path('RunSegments.lean').write_text(s)

