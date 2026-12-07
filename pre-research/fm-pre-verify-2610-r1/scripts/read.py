from pathlib import Path
import re
import subprocess
root=Path('checkout')
files=[root/p for p in subprocess.check_output(['git','-C','checkout','diff','--name-only','origin/main','HEAD'],text=True).splitlines()]
for f in files:
 t=f.read_text()
 print('\n###',f.stem)
 for m in re.finditer(r'/-(?:!|\*\*|--|\-)?[\s\S]*?-/',t):
  print(t[:m.start()].count('\n')+1,' '.join(m[0].splitlines()))
