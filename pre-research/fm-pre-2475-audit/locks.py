from build import root,runlean
from pathlib import Path
import json,hashlib,sys,subprocess
phase=sys.argv[1]
tool=root/'build/tool'; src=root/'src'; swap=root/'build/swap-src'
if not (tool/'EnvGates.olean').exists():
    runlean([tool],['-DautoImplicit=true','-DrelaxedAutoImplicit=true',f'--root={root}/evidence','-o',tool/'EnvGates.olean',root/'evidence/EnvGates.lean'],check=True)
libs=[root/'build'/phase]
if phase=='both':
    f=Path('Chan/Defs/Limits/Liveness.lean')
    original=(src/f).read_text()
    a=original.index('def CanonicalUniqueSpec ')
    b=original.index('\n\n',a)
    report=(root/'evidence/REPORT.md').read_text()
    a1=report.index('def CanonicalUniqueSpec ',report.index('### A4 推荐写法与理由'))
    b1=report.index('\n```',a1)
    edited=original[:a]+report[a1:b1]+original[b:]
    new=root/'build/both-src'/f
    new.parent.mkdir(parents=True,exist_ok=True)
    new.write_text(edited)
    (root/'build/both'/f.parent).mkdir(parents=True,exist_ok=True)
    # 同一个 Chan 模块根不能拆在两条 LEAN_PATH 上。保留单改产物，仅重编双改依赖闭包。
    import re,shutil
    from build import compile
    tree=root/'build/both-src'; out=root/'build/both'; prior=root/'build/swap'
    shutil.copytree(swap,tree,dirs_exist_ok=True)
    new.write_text(edited)
    ms={'.'.join(q.relative_to(tree).with_suffix('').parts):q for q in tree.rglob('*.lean')}
    touched={'Chan.Defs.Limits.Liveness'}
    while True:
        old=set(touched)
        for m,q in ms.items():
            code=re.sub(r'/\-.*?\-/','',q.read_text(),flags=re.S)
            if set(re.findall(r'^(?:(?:public|meta) +)*import +(?:all +)?([\w.]+)',code,re.M)) & old: touched.add(m)
        if old==touched:break
    for q in prior.rglob('*'):
        if not q.is_file(): continue
        rel=q.relative_to(prior)
        m='.'.join((*rel.parts[:-1],rel.name.split('.')[0]))
        if m in touched:continue
        dest=out/rel;dest.parent.mkdir(parents=True,exist_ok=True)
        if not dest.exists():dest.symlink_to(q)
    assert compile(tree,out,only=touched)
    subprocess.run(['diff','-u',src/f,new],stdout=open(root/'logs/规格补丁.txt','w'))
mods=sorted('.'.join(p.relative_to(src).with_suffix('').parts) for p in src.rglob('*.lean'))
p=root/f'build/{phase}-lock-rows'
with p.open('w') as output: runlean([tool,*libs],['--run',root/'checks/LockRun.lean',*mods],stdout=output,check=True)
locks={}; refs=[]
for line in p.open():
    row=json.loads(line)
    if row[0]=='ref': refs.append(row); continue
    assert row[0]=='lock' and row[1] not in locks
    locks[row[1]]=hashlib.sha256(json.dumps(row[3],ensure_ascii=False,separators=(',',':')).encode()).hexdigest()
baseline=json.load(open(src/'statement-lock.json'))
print('已导入模块',len(mods),'锁数',len(locks),'新增',sorted(locks.keys()-baseline.keys()),'消失',sorted(baseline.keys()-locks.keys()))
diffs=[k for k in sorted(locks.keys()&baseline.keys()) if locks[k]!=baseline[k]]
print('变化数',len(diffs),'变化名',diffs)
for k in diffs:print(k,baseline[k],locks[k])
for r in sorted(refs):print(*r)
