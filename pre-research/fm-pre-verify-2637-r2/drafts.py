from pathlib import Path
from subprocess import check_output
def git(*a):return check_output(['git',*a])
b='6ee0c9cdf6ba31283d94883f2830aa833cde8109'
h='05352f98e8ecba6f5c013ce3e626a69a597daea4'
o='e0b11622d5113a07ed7ac698a15b4511e9d2dd8d'
drafts={'83':'ca37593bd1d3633a744fb38c7d7f611dbc8131b8','84':'c16c5d9a2cd661aeec3c69fe44473f65f0206f37','85':'687e41e240c66c46b5c24e1af9b5a5cf4a26873c'}
old_total=new_total=oldt=newt=0
matched={o:[],h:[]}
for p in git('diff','--name-only',b,h).decode().splitlines():
 k=Path(p).name[2:4]
 v=git('show',drafts[k]+':pre-research/fm-pre-w4-audit-draft-fm'+k+'/draft/'+p)
 ov=git('show',o+':'+p); nv=git('show',h+':'+p)
 for rev,s in [(o,ov),(h,nv)]:
  if s==v:matched[rev].append(Path(p).stem)
 old_total+=ov.count(b'\n');new_total+=nv.count(b'\n')
 oldt+=sum(x.startswith(b'theorem ') for x in ov.splitlines())
 newt+=sum(x.startswith(b'theorem ') for x in nv.splitlines())
 print(Path(p).stem,ov.count(b'\n'),nv.count(b'\n'),ov==v,nv==v)
print('行数',old_total,new_total,'公开 theorem',oldt,newt)
for rev,ns in matched.items():print(rev,len(ns),'、'.join(ns))

