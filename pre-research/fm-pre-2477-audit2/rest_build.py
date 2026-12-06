from pathlib import Path
import subprocess as s
from sys import executable
p=Path('formal_math')
mods=['.'.join(x.relative_to(p).with_suffix('').parts) for x in sorted(p.rglob('*.lean')) if
      x.parts[1] in ('Chan','ChanTest','ChanExplore') or x.name=='Chan.lean']
s.run([executable,'rebuild.py',*mods],check=True)
s.run(['./lean.sh','-D','autoImplicit=false','-D','relaxedAutoImplicit=false','-D','linter.unusedVariables=true','-D','warningAsError=true','-o',str(Path('private-lib/ChanExplore.olean').resolve()),'ChanExplore.lean'],check=True)
