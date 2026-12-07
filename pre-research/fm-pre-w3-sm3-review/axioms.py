from pathlib import Path
import re
t=Path('Stmts.lean').read_text()
names=re.findall(r'^theorem (\S+)',t,re.M)
Path('formal_math/Dependencies.lean').write_text('import ExactReview\nimport Compare\n'+'\n'.join('#print axioms ExactReview.'+n for n in names)+'\n'+'\n'.join('#print axioms Compare.'+n for n in ('invF','invN','reset','point','anchors','stages'))+'\n')
