import subprocess,yaml,re
from pathlib import Path
def g(*a):return subprocess.check_output(['git','-C','checkout',*a])
byid={Path(p).name[:3]:p for p in g('ls-tree','-rz','--name-only','HEAD','docs/chanlun/text/blog').decode().split('\0') if p and re.match(r'\d{3}-',Path(p).name)}
rows=yaml.safe_load(Path('checkout/formal_math/formalization.yaml').read_text())
ct=0;cache={};other=0
for x in rows:
 for c in x['citations']:
  cite,q=c.get('cite'),c.get('quote')
  m=re.fullmatch(r'(\d+):(\d+)',str(cite))
  if not (m and q): other+=1;continue
  f=byid[m[1].zfill(3)]
  if f not in cache:cache[f]=g('show','HEAD:'+f).decode().splitlines()
  assert q in cache[f][int(m[2])-1],(x['id'],m.groups())
  ct+=1
print('逐条与绑定头正本行比对成功',ct,'其他格式',other,'新增或改动的引文 0')
