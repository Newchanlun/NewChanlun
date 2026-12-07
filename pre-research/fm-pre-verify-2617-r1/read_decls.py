import re, pathlib as p, subprocess as sp
D=p.Path(__file__).parent
W=p.Path('/Volumes/AgentStorage/fm/work/verify-2617-r1')
files=[W/x.split('\t')[1] for x in (D/'paths.txt').read_text().splitlines()]
def docs(f):
 s=f.read_text()
 for m in re.finditer(r'/-(?:!|-)[\s\S]*?-/',s):
  n=s[:m.start()].count('\n')+1
  after=s[m.end():].lstrip()
  if after.startswith('private ') and not m[0].startswith('/-!'): continue
  sig=after.split(':=',1)[0] if not m[0].startswith('/-!') else ''
  print(n,m[0],sig[:1800],sep='\n')
if __name__=='__main__':
 for f in files:
  print(f.name);docs(f)

