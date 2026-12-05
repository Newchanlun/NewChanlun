from pathlib import Path
import subprocess
from build import root
sha='d30836a667445adfa75ea4193db4a38af032f03f'
for p,remote in [*((p,'formal_math/'+str(p.relative_to(root/'src'))) for p in sorted((root/'src/Chan/Defs').rglob('*.lean'))),*((p,('docs/chanlun/text/blog/' if p.name.startswith('038') else '.chanlun/definitions/')+p.name) for p in sorted((root/'refs').iterdir()))]:
    data=subprocess.check_output(['gh','api',f'repos/Newchanlun/NewChanlun/contents/{remote}?ref={sha}','-H','Accept: application/vnd.github.raw'])
    assert p.read_bytes()==data,remote
    print('原始字节相同',remote,flush=True)
