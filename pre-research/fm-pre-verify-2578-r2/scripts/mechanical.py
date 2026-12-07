from pathlib import Path
import subprocess,re,yaml,difflib,json
R=Path('checkout')
def git(*args):return subprocess.check_output(['git','-C',str(R),*args])
def blob(r,p):return git('show',r+':'+p)
def strip(src):
    pat=re.compile(rb'"(?:[^"\\]|\\.)*"|--[^\n]*|/-')
    out=b'';i=0
    while m:=pat.search(src,i):
        out+=src[i:m.start()]; i=m.end()
        if m[0].startswith(b'"'):out+=m[0]
        elif m[0]==b'/-':
            depth=1
            for z in re.finditer(rb'/-|-/',src[i:]):
                depth+=1 if z[0]==b'/-' else -1
                if not depth: i+=z.end();break
            else:raise ValueError('注释未闭合')
    return out+src[i:]
def norm(s):return s.replace('`','').replace('**','')
paths=git('diff','--name-only','HEAD^2','HEAD').decode().splitlines()
texts=[]
for p in paths:
 if not p.endswith('.lean'): continue
 a,b=[blob(r,p) for r in ['HEAD^2','HEAD']]
 sa,sb=map(strip,[a,b])
 can=lambda x:b'\n'.join(line.rstrip() for line in x.splitlines() if line.strip())+b'\n'
 print(p, '逐字节',len(sa),len(sb),sa==sb,'非空代码行',len(can(sb)),can(sa)==can(sb))
 if sa!=sb: print(''.join(difflib.unified_diff(sa.decode().splitlines(True),sb.decode().splitlines(True),n=1)))
 qa=lambda x:re.findall(rb'^\s*(\[\d{3}:\d+\][^\n]*)',x,re.M)
 assert qa(a)==qa(b)
 print('原有引文行',len(qa(a)))
 texts+= [x[1:] for x in git('diff','-U0','HEAD^2','HEAD','--',p).decode().splitlines() if x.startswith('+') and not x.startswith('+++')]
y='formal_math/formalization.yaml'; hist='formal_math/HISTORY.md'
old,new=[yaml.safe_load(blob(r,y)) for r in ['HEAD^2','HEAD']]
assert len(old)==len(new)==46
ids=[]
for o,n in zip(old,new):
 if o==n:continue
 assert set(o)==set(n) and [k for k in o if o[k]!=n[k]]==['history_revision']
 id=n['id'];ids.append(id)
 s=o['history_revision'];t=n['history_revision']
 if t.startswith(s):texts.append(t[len(s):])
 else:texts.append(t[t.index('两条字面命题的否定定理'):t.index('依 #2560 与 PR')])
assert ids==['B-1','B-4','B-7','B-13','B-19']
raw=git('diff','-U0','HEAD^2','HEAD','--',y).decode().splitlines()
edits=[s for s in raw if re.match(r'^[+-](?![+-])',s)]
assert len(edits)==10 and all(re.match(r'^[+-]\s+history_revision:',s) for s in edits)
for ref in ['HEAD^2','HEAD']:
 ym={v['id']:v['history_revision'] for v in yaml.safe_load(blob(ref,y)) if v['history_revision']}
 hm=dict(re.findall(r'^- \*\*(B-\d+)\*\*（[^）]*）：(.+)$',blob(ref,hist).decode(),re.M))
 assert ym.keys()==hm.keys() and all(norm(ym[k])==norm(hm[k]) for k in hm)
 print(ref,'同句',len(hm))
print('状态字段', [k for k in new[0] if k in ('audit_status','target_audit_status','delivery_state','disposition')]);print('已否证的实际模块',[(v['id'],v['target_modules']) for v in new if v['audit_status']=='已否证'])
assert not git('diff','HEAD^2','HEAD','--','formal_math/statement-lock.json')
fq=sorted(set(re.findall(r'(?:ChanTest|Chan)(?:\.[A-Za-z0-9_?]+)+','\n'.join(texts))))
mods=[n for n in fq if (R/'formal_math'/(n.replace('.','/')+'.lean')).is_file()]
mods.remove('Chan.Defs.Alt.Zigzag')  # 同名文件中的缩写，已经用 #check 解析
decl=set(fq)-set(mods)
print('名称',len(decl),mods)
ref=Path('../fm-pre-decl-ledger-b-rework/scripts/check_refs.lean').read_text()
cand=set(re.findall(r'^#check @(.*)$',ref,re.M));print('作者名称与自主采集之差',sorted(cand-decl),sorted(decl-cand))
imports=re.findall(r'^import .*',ref,re.M)
shorts="""open Chan.Defs.Signal Chan.Defs.Level Chan.Defs.Alt
#check @Option.none
#check @some
#check true
#check false
#check fun {P : Type} [LinearOrder P] (d : Decomposition P) => d.steps
#check fun {P : Type} [LinearOrder P] (d : Decomposition P) => d.steps.length
#check fun {P : Type} [LinearOrder P] (d : Decomposition P) (i : Nat) => d.steps[i]?.map Seg.dir
#check fun (r : BlockRule) => r.rank
#check @List.length
#check @List.map
#check @Option.map
"""
Path('scripts/解析.lean').write_text('\n'.join(imports+['#check @'+n for n in sorted(decl)])+'\n'+shorts)
pr=Path('PR.md').read_text()
ps=re.findall(r'改(前|后)（(?:基线|提交) `[0-9a-f]+` 第 (\d+) 至 (\d+) 行）：\n```lean\n(.*?)\n```',pr,re.S)
for (state,i,j,s),file in zip(ps,['Signal/Phase']*2+['Signal/Points']*2+['Dynamics/Divergence']*2+['Signal/Points']*4):
 assert s=='\n'.join(blob('HEAD^2' if state=='前' else 'HEAD','formal_math/Chan/Defs/'+file+'.lean').decode().splitlines()[int(i)-1:int(j)])
assert len(ps)==10
for part in pr.split('#### ')[1:]:
 id=part.split('（')[0];blocks=re.findall(r'```text\n(.*?)\n```',part,re.S)
 for block in blocks:
  assert any(block in blob(r,hist).decode() or block in [v['history_revision'] for v in yaml.safe_load(blob(r,y))] or any(block in (v['history_revision'] or '') for v in new+old) for r in ('HEAD','HEAD^2')),(id,block[:80])
print('正文10个代码块及五条台账摘录通过')
