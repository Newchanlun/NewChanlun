from pathlib import Path
from sys import argv
import re

out = Path(argv[1])
raw = (out / 'Fm21Stmts.lean').read_text()
names = ('realized_stage_seam', 'confirmed_present_cut_descends',
         'parent_has_unique_rightmost_descendant', 'empty_canonical_iff_all_valid_empty')
prefix = raw.split('/-- 实现出的正深度层', 1)[0]
aux = raw.split('def cutPresent ', 1)[1].split('\n\n', 1)[0]
text = [prefix, 'def cutPresent ' + aux + '\n']
for name in names:
    signature = re.search(r'^theorem ' + name + r'([\s\S]*?) := by\n  sorry', raw, re.M)[1]
    for tactic in ('rfl','decide','simp','omega','grind','aesop'):
        text.extend((f'-- {name} {tactic}', f'example{signature} := by\n  {tactic}\n'))
text.append('end Chan.Proofs.LevelTowerBasics\n')
Path('Probe.lean').write_text('\n'.join(text))

w = (out / 'Fm21Witnesses.lean').read_text()
ns = 'ChanTest.LevelTowerWitnesses'
theorems = re.findall(r'^(?:private )?theorem (\w+)', w, re.M)
private = re.findall(r'^private theorem (\w+)', w, re.M)
public = [t for t in theorems if t not in private]
assert len(public) == 10, public
Path('Axioms.lean').write_text(w.replace(f'end {ns}', '\n'.join('#print axioms ' + t for t in public + ['lawful']) + f'\n\nend {ns}'))
