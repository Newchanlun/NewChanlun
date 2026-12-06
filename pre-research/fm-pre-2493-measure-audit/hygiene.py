from pathlib import Path
import re
for p in sorted(Path('formal_math/ChanExplore/Measure2493').glob('*.lean')):
 s=p.read_text()
 while re.search(r'/-',s):
  t=re.sub(r'/-(?:(?!/-|-/)[\s\S])*-/', '', s)
  assert t != s
  s=t
 s=re.sub(r'--[^\n]*','',s)
 hits=re.findall(r'\b(?:sorry|native_decide|axiom|unsafe|implemented_by|extern|admit|trustCompiler|ofReduceBool)\b',s)
 print(p.name,hits)
 assert not hits
