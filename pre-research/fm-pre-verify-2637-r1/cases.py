import json
from pathlib import Path
rows=list(map(json.loads,Path('formal_math/sources/cases/fm60a/author-statements/kernel-cases.jsonl').read_text().splitlines()))
for o in rows:
 print(o['case_id'],o['group'],o['real_market_dependency'])
 if o['case_id'][-3:] not in ('026','031','043'):continue
 print(o.keys())
 for c in o['cites']:
  p,=list(Path('docs/chanlun/text/blog').glob(c['lesson']+'-*.md'));txt=p.read_text().splitlines()
  a,b=c['char_span'];line=txt[c['line']-1]
  print(f"{c['lesson']}:{c['line']}",c['speaker'],c['zone'],line[a:b]==c['quote'],c['quote'])
 for k in ('atomic_statements','author_statements','statements','missing_inputs','local_rerun'):
  if k in o:print(o[k])

