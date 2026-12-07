import re, subprocess
from pathlib import Path
s=Path('Fm15BStmts.lean').read_text()
tacs='rfl decide simp omega grind aesop'.split()
header=s.split('theorem dir_flip_flip')[0]
pat=r'^theorem (\S+)(.*?):= by\s+sorry'
rows=re.findall(pat,s,re.M|re.S)
assert len(rows)==37
body=header+'set_option linter.unusedTactic false\nset_option linter.unusedVariables false\nset_option linter.unusedSimpArgs false\n'
for j,(name,sig) in enumerate(rows,1):
    for t in tacs:
        body+=f'\nexample {sig} := by\n  first\n  | ({t}; done)\n  | trace "未关 {j} {t}"; sorry\n'
body+='end Chan.Proofs.AltBasics\n#check True\n'
Path('Probes.lean').write_text(body)

