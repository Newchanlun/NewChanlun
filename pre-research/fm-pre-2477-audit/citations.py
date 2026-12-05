from pathlib import Path
import subprocess,re
from urllib.parse import quote
commit='d30836a667445adfa75ea4193db4a38af032f03f'
report=Path('REPORT.source.md').read_text()
for num,lines in [('020',[44,58,60]),('018',[64]),('036',[30])]:
 path=f'docs/chanlun/text/blog/{num}-第{int(num)}课.md'
 raw=subprocess.check_output(['gh','api',f'repos/Newchanlun/NewChanlun/contents/{quote(path)}?ref={commit}','-H','Accept: application/vnd.github.raw']).decode()
 out=raw.splitlines();bound=next(i for i,l in enumerate(out,1) if '↑正文' in l);print(path,'界标',bound,out[bound-1])
 for i in lines:
  orig=out[i-1]
  quoted=re.search(r'`'+num+':'+str(i)+r'`（[^\n]*\n\s*> (.+)',report).group(1)
  print(i,'原行',repr(orig),'\n引文',repr(quoted),'\n连续逐字片段',quoted in orig,'全行相同',quoted==orig,'界内',i<bound)
 if num=='020':print('56',out[55])
p='.chanlun/definitions/zhongshu.md'; b=subprocess.check_output(['gh','api',f'repos/Newchanlun/NewChanlun/contents/{p}?ref={commit}','-H','Accept: application/vnd.github.raw'])
Path('build/zhongshu.md').write_bytes(b)
