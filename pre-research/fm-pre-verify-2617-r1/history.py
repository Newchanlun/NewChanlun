from gen import *
from subprocess import check_output as sh
def g(*a):return sh(['git','-C',str(W),*a]).decode().strip()
B='47b8cdd626e3e3ed93d7ceff7c1cb5e697da7295'
H='7171ee197302ab0a101903ffd29b2ff4ec73a53e'
assert g('merge-base',B,H)==B
for m in g('rev-list','--first-parent','--merges',B+'..'+H).splitlines():
 x,y=g('show','-s','--format=%P',m).split()
 mb=g('merge-base',x,y)
 d=g('diff','--name-status',mb,y)
 assert d==g('diff','--name-status',x,m)
 for z in d.splitlines():
  flag,fn=z.split('\t')
  assert flag=='A'
  assert g('rev-parse',y+':'+fn)==g('rev-parse',m+':'+fn)
 print(m,y,d.replace('\n','; '))
print(g('diff','--numstat','HEAD^','HEAD'))
print(g('diff','-U0','HEAD^','HEAD'))

