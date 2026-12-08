from pathlib import Path
from subprocess import check_output
import re,yaml
for r in ('dbb91e0d','e956ca00'):
 read=lambda p:check_output(['git','show',f'{r}:formal_math/{p}']).decode()
 hist=read('HISTORY.md').splitlines()
 ids={int(re.match(r'^- \*\*B-(\d+)\*\*',s)[1]) for s in hist if re.match(r'^- \*\*B-(\d+)\*\*',s)}
 groups=yaml.safe_load(read('formalization.yaml'))
 want={i for i,g in enumerate(groups,1) if g['history_revision'] is not None}
 print(r,len(hist),len(ids),len(want),sorted(want-ids),sorted(ids-want))
 print([(k,len([g for g in groups if k in g['exact_proposition']])) for k in ['043:30']])
 print('86 example not in list',re.search(r'ChanTest\.Closeout2320Regressions\.w11c_core_break_without_retest',groups[0]['history_revision']) is not None)
