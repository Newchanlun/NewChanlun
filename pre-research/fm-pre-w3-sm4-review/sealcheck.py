from pathlib import Path
import re
blog=next(Path('docs/chanlun/text/blog').glob('108-*')).read_text().splitlines()
for draft in ['F','N']:
 s=Path(draft+'.lean').read_text()
 for i,l in enumerate(s.splitlines(),1):
  m=re.match(r'\[108:(14|36)\] (.*?)(?: -/)?$',l)
  if m:
   assert m[2]==blog[int(m[1])-1],(draft,i)
   print(draft,i,m[1])
 assert not re.search(r'^\s*(?:noncomputable|partial|unsafe|axiom|extern)|\b(?:sorry|admit|native_decide|implemented_by)\b|set_option linter|import Mathlib',s,re.M)

