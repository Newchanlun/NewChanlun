import subprocess as s
from pathlib import Path
import sys
files=sum([(Path(sys.argv[1])/f).read_text().splitlines() for f in ['pr.txt','up.txt']],[])
rows=s.check_output(['git','ls-tree','69eba28b275f6512b3423a0a5cc75033322d4752',*files]).splitlines()
assert len(rows)==42
oids=[row.split()[2] for row in rows]
s.run(['git','fetch','--no-tags','--no-write-fetch-head','--recurse-submodules=no','--stdin','origin'],input=b'\n'.join(oids)+b'\n',check=True)
