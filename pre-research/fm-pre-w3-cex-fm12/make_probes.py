from pathlib import Path
import re
D = Path(__file__).resolve().parent
source = (D / 'Fm12Stmts.lean').read_text()
tactics = ['rfl', 'decide', 'simp', 'omega', 'grind', 'aesop']
for tac in tactics:
    # 匿名 example 不向后面的探针提供任何草稿定理。
    out = re.sub(r'(?m)^theorem (\S+)', 'example', source)
    out = out.replace(':= by sorry', ':= by\n  ' + tac)
    (D / f'Probe_{tac}.lean').write_text(out)

