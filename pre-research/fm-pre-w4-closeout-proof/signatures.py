from pathlib import Path
import re, sys
root=Path('/var/tmp/fm-pre-w4-closeout-proof/formal_math')
for module in sys.argv[1:]:
    f=next(root.rglob(module+'.lean'))
    print(f.relative_to(root))
    raw=f.read_text()
    print('\n'.join(x for x in raw.splitlines() if x.startswith(('namespace ','open ','variable '))))
    for m in re.finditer(r'^(?:theorem|(?:noncomputable )?def|abbrev)\s+.*?(?=\s+:=|\s+where\b)', raw,re.M|re.S):
        print(str(raw.count('\n',0,m.start())+1),m[0])
