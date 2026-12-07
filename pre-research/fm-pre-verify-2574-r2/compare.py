from pathlib import Path
import subprocess as sp, re,yaml,difflib,json
def g(*args):return sp.check_output(['git','-C','checkout',*args],text=True).strip()
a='a63ec84e2f90bb7628bf4bc31574f461cf1c9feb'; d='d8a0257c3d8689e1a86c43a3c0e3f534eaf5b275'; h=g('rev-parse','HEAD'); b='b29b1f92c761b6b19f1f810e37f245396ed0459d'; o='5231e791b9d0a748838fde20c330745b259206b4'
assert g('show','-s','--format=%P',h)==d+' '+b
assert g('merge-base',b,h)==b
tree=g('merge-tree','--write-tree',d,b);assert tree==g('rev-parse',h+'^{tree}')
print('合并树',tree)
for label,left,right in [('返修',a,d),('主干',o,b),('合并后对返修提交',d,h),('净补丁',b,h)]:
 print(label,g('diff','--numstat',left,right))
p=sp.check_output(['git','-C','checkout','diff',b,h])
pid=sp.check_output(['git','patch-id','--stable'],input=p).decode().split()[0]
print('补丁标识',pid);assert pid=='cc3d1b9f4f1ec4db309dbbbbc45a94c9f9469798'
assert not g('diff',b,h,'--','formal_math/statement-lock.json')
paths=lambda l,r:set(g('diff','--name-only',l,r).splitlines())
assert paths(a,d)=={'formal_math/formalization.yaml','formal_math/HISTORY.md'} and paths(o,b).isdisjoint(paths(b,h)) and paths(o,b)==paths(d,h)
def show(rev,f):return g('show',rev+':formal_math/'+f)
def rows(rev):return {r['id']:r for r in yaml.safe_load(show(rev,'formalization.yaml'))}
old,new=rows(a),rows(h);base=rows(b)
changed=[]
for k in new:
 for other in [old,base]:
  assert {j:v for j,v in new[k].items() if j!='history_revision'}=={j:v for j,v in other[k].items() if j!='history_revision'}
 if old[k]!=new[k]: changed.append(k)
assert changed==['B-1','B-6','B-18','B-19']
hist=dict(re.findall(r'^- \*\*(B-\d+)\*\*（[^）]+）：(.*)$',show(h,'HISTORY.md'),re.M)); norm=lambda x:x.replace('`','').replace('**','')
assert len(hist)==35 and {k:norm(v['history_revision']) for k,v in new.items() if v['history_revision']}=={k:norm(v) for k,v in hist.items()}
print('同步',len(hist),'返修',changed,'状态及其他字段未动')
def names(rev):
 texts=[(r['history_revision'] or '')[len(base[k]['history_revision'] or ''):] for k,r in rows(rev).items()]
 texts += [x[1:] for x in g('diff','-U0',b,rev,'--','formal_math/Chan/Defs').splitlines() if x.startswith('+') and not x.startswith('+++')]
 return set(re.findall(r'\b(?:Chan|ChanTest|ChanDyn|ChanExplore)(?:\.[A-Za-z0-9_?]+)+','\n'.join(texts)))
s,t=names(a),names(h);print('两轮全名',len(s),len(t),'新增',t-s,'删去',s-t)
Path('logs/返修差分.txt').write_text(g('diff','-U0',a,d))
r1=Path('../fm-pre-verify-2574-r1/sources/pr2574.md').read_text().splitlines()
r2=Path('PR正文.md').read_text().splitlines()
Path('logs/正文差分.txt').write_text('\n'.join(difflib.unified_diff(r1,r2,n=0)))
