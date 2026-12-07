from pathlib import Path
import json,re,subprocess as sp,yaml
from os import chdir
chdir(Path(__file__).resolve().parent)
h='8fb88cddd721970df563cc3c200414d2ebe35174'
b='ffa1f20a528b31c8e71a733b2d13e6b1436b5ecb'
o='1734b707339e363b973e74fefc54b77cd6653772'
def git(*cmd):return sp.check_output(['git','-C','checkout',*cmd])
def val(*cmd):return git(*cmd).decode().strip()
pr=json.loads(Path('PR.json').read_text())
assert (pr['headRefOid'],pr['baseRefOid'],pr['baseRefName'])==(h,b,'main')
assert val('rev-parse','HEAD^')==o and val('merge-base',b,h)==b
patch=sp.check_output(['git','patch-id','--stable'],input=git('diff',b,h)).decode().split()[0]
assert patch=='0d775a5a56a8c458ab76ecfcf2503812beee6268'
names=val('diff','--name-only',b,h).splitlines()
assert sorted(names)==sorted(p['path'] for p in pr['files']) and len(names)==8
print(h,b,'main',patch,'相对基线文件数',len(names))
p='formal_math/Chan/Audit/Literal/PenAndSegment.lean'
y='formal_math/formalization.yaml'
m='formal_math/HISTORY.md'
assert set(val('diff','--name-only',o,h).splitlines())=={p,y,m}
read=lambda rev,path:git('show',rev+':'+path).decode()
s='确认段至少一根，且至少一根的低点严格高于上边沿；项目没有另设多根持续确认的门槛。'
s2='本次只登记这两条字面命题。两条否定已在仓外验证，待独立的 audit PR 入库；B-7 整组仍以笔规则分离为目标，实际审核状态保持为空。'
z=read(o,p)
for old in ['本确认标准没有规定最少持续根数，这是项目的选择。','该站稳确认标准没有最少持续根数，这是项目的选择。']:
 assert z.count(old)==1;z=z.replace(old,s)
assert z==read(h,p)
for path in (y,m):
 old='它们的否定定理待下一个 audit 角色的 PR 入库。'
 z=read(o,path);assert z.count(old)==1 and z.replace(old,s2)==read(h,path)
rows=yaml.safe_load(read(h,y));normalize=lambda t:t.replace('**','').replace('`','')
ys={r['id']:normalize(r['history_revision']) for r in rows if r.get('history_revision')}
ls=re.findall(r'^- \*\*([A-Z]+-\d+)\*\*（[^）]+）：(.*)$',read(h,m),re.M)
assert len(rows)==46 and len(ys)==len(ls)==35 and ys=={k:normalize(v) for k,v in ls}
r=next(r for r in rows if r['id']=='B-7')
assert r['audit_status'] is None and r['target_audit_status']=='已分离'
print('逐字节替换验证通过：三文件四行。修订 35/35 相等；B-7 目标已分离，实际为空。')
for path in ['formal_math/statement-lock.json','.github/devskim-reviewed-1488.json']:
 ids=[val('rev-parse',v+':'+path) for v in (o,h)];assert ids[0]==ids[1];print(path,*ids)
path='formal_math/statement-lock.json'
old,new=(read(v,path) for v in (b,h));ob,nb=map(json.loads,(old,new));add=nb.keys()-ob.keys()
assert len(add)==2 and len(ob)==3562 and len(nb)==3564 and old==''.join(l for l in new.splitlines(True) if not any('"'+k+'"' in l for k in add))
print(val('diff','--numstat',b,h,'--',path));print(*sorted(add),sep='\n')
