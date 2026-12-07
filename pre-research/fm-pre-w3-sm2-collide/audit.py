from pathlib import Path
import re
p=Path('PACK.md').read_text()
quotes=re.findall(r'^  > (.*)$',p,re.M)
for fn in ('TimelineF.lean','TimelineN.lean'):
    s=Path(fn).read_text()
    print(fn, len(s.encode()))
    for n,line in enumerate(s.splitlines(),1):
        m=re.match(r'\[108:(14|36)\] (.+)',line)
        if m:
            print(n,m[1],m[2].removesuffix(' -/')==quotes[0 if m[1]=='14' else 1])
