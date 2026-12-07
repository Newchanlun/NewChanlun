from pathlib import Path
import re
p=Path('Witnesses.lean')
s=p.read_text().replace('import Chan.Defs.Base.Pen','module\npublic import Chan.Defs.Base.Pen\n@[expose] public section',1)
for old,new in [('fs','formingData'),('es','extendingData'),('bars','mkBars'),('Forbidden','ExcludedOnFreeInputs')]:
    s=re.sub(r'\b'+old+r'\b',new,s)
s=s.replace('def formingData','/-- #2596：每对为点价与极值下标，列表含追加的末根。 -/\ndef formingData')
s=s.replace('def mkBars','/-- 固定来源跨度以重放第一轮；对偶翻转价格，不改下标。 -/\ndef mkBars')
p.write_text(s)
