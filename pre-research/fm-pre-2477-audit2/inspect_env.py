from pathlib import Path
import subprocess as s,sys
import check_hygiene_and_baseline as h
h.BASE=Path.cwd();h.FM=h.BASE/'formal_math';h.LOGS=h.BASE/'logs'
assert h.run_hygiene()
p=Path('formal_math/ChanExplore/Step2477/AuditAxioms.lean')
text=p.read_text().replace('import Lean','import ChanExplore.Step2477.AuditAxioms\nimport ChanExplore.Step2477.CrossCheck\nimport Lean',1).replace('`ChanExplore.Step2477.Witnesses\n  ]','`ChanExplore.Step2477.Witnesses,\n    `ChanExplore.Step2477.AuditAxioms,\n    `ChanExplore.Step2477.CrossCheck\n  ]',1)
Path('formal_math/AuditEnv.lean').write_text(text)
with open('logs/full_env.log','w') as f:s.run(['./lean.sh','AuditEnv.lean'],stdout=f,stderr=s.STDOUT,check=True)
