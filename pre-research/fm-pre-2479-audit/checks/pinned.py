from pathlib import Path
import subprocess as s, concurrent.futures as cf, urllib.parse as u
r='/Users/silencehan/Projects/NewChanlun'
sha='d30836a667445adfa75ea4193db4a38af032f03f'
def paths(p):
 return s.check_output(['git','-C',r,'ls-tree','-r','-z','--name-only',sha,p]).decode().split('\0')[:-1]
def fetch(p):
 b=s.check_output(['gh','api','repos/Newchanlun/NewChanlun/contents/'+u.quote(p)+'?ref='+sha,'-H','Accept: application/vnd.github.raw'])
 assert b==s.check_output(['git','-C',r,'show',sha+':'+p]),p
 if p.startswith('formal_math/'):
  assert Path('NEW4',p.removeprefix('formal_math/')).read_bytes()==b,p
 else:
  q=Path('build/pin',p);q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(b)
 return p,len(b)
lean=paths('formal_math/Chan')+paths('formal_math/ChanTest')
lean=[p for p in lean if p.endswith('.lean')]
cp=['formal_math/'+p.relative_to('NEW4').as_posix() for d in ['Chan','ChanTest'] for p in Path('NEW4',d).rglob('*.lean')]
print('固定树与拷贝的文件差集',set(lean)^set(cp),flush=True)
docs=['.chanlun/definitions/'+f+'.md' for f in ['beichi','zoushi','qushi','level_recursion','zhongshu']]
blog=[p for p in paths('docs/chanlun/text/blog') if p.endswith('.md')]
import sys
already=set()
if '--resume' in sys.argv:
 already={line.rsplit(' ',1)[0] for line in Path('logs/pinned-first.log').read_text().splitlines()[1:]}
with cf.ThreadPoolExecutor(3) as ex:
 for p,n in ex.map(fetch, [p for p in cp+docs+blog if p not in already]): print(p,n,flush=True)
