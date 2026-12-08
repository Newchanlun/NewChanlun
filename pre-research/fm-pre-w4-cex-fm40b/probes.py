from pathlib import Path
import re
root = Path('/var/tmp/fm-pre-w4-cex-fm40b')
source = (root/'Fm40bStmts.lean').read_text()
start = source.index('\ntheorem ')
head = source[:start]
rx = r'(?ms)^theorem (\w+)(.*?) := by\s+sorry'
tactics = 'rfl decide simp omega grind aesop'.split()
found = re.findall(rx, source)
assert len(found) == 49
out = [head, '\nset_option maxHeartbeats 70000\n']
for i,(name, signature) in enumerate(found, 1):
    for tactic in tactics:
        out.append(f'theorem t{i}_{tactic}{signature} := by\n  first | (solve | {tactic}); trace "{i} {name} {tactic} 通过" | (trace "{i} {name} {tactic} 未证完"; sorry)\n')
    if name == 'isConcat_adjacent':
        out.append(f'theorem {name}{signature} := by sorry\n')
out.append('end Chan.Proofs.StructImpulseBasics\n')
(root/'Probes.lean').write_text('\n'.join(out))
