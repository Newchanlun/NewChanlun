from pathlib import Path
from collections import Counter
import json,re,hashlib,subprocess as sp,yaml
r=Path("/Volumes/AgentStorage/fm/work/verify-2607-r1")
b="703d9e2c18c6b604016e41f6fcc149f0f4abe38e"; h="31444e8cde4f5d4ffff422545ee134df4a89469e"
p="formal_math/Chan/Defs/Signal/Rhythm.lean"; lock="formal_math/statement-lock.json"
sealed="ba17b8449a677874ef511bc28338af17a7b13f02"; pack="33beaa8cff286eb555e4b0421f9ed602b04b5098"
def git(*a,**kw): return sp.check_output(["git","-C",r,*a],**kw)
def blob(c,p): return git("show",c+":"+p)
print("浅克隆",git("rev-parse","--is-shallow-repository").decode().strip())
print(git("diff","--name-status",b,h).decode().strip())
print(git("diff","--numstat",b,h).decode().strip())
print(sp.check_output(["git","patch-id","--stable"],input=git("diff",b,h)).decode().strip())
print("合并基点",git("merge-base",b,h).decode().strip())
first=git("rev-parse",h+"^1").decode().strip()
print(git("show","-s","--format=%H %P %T",h,first).decode().strip())
print("自动合并树",git("merge-tree","--write-tree",first,b).decode().strip())
print("引文包根提交",git("rev-list","--max-parents=0",pack).decode().strip())
print("引文包",git("ls-tree",pack,"pack/w3-sm/PACK.md").decode().strip())
for ref,c in [("w3-sm",pack),("w3-stmts",sealed)]:
    print("孤立分支",ref,git("rev-list","--max-parents=0","origin/pack/"+ref).decode().strip())
    sp.run(["git","-C",r,"merge-base","--is-ancestor",c,"origin/pack/"+ref],check=True)
    print("与基线有公共祖先",sp.run(["git","-C",r,"merge-base",c,b],stdout=sp.DEVNULL).returncode==0)
f=blob(h,p); s=blob(sealed,"pack/w3-stmts/draft/RhythmFused2.lean")
print("封闸稿、候选 SHA-256",hashlib.sha256(s).hexdigest(),hashlib.sha256(f).hexdigest(),"字节相同",f==s)
print("源码行数",len(f.splitlines()),"导入",re.findall(r'^(?:public )?import .+$',f.decode(),re.M))
print("禁用构造命中",re.findall(r'\b(?:sorry|admit|native_decide|axiom|unsafe|extern|implemented_by|partial)\b|\bset_option\s+linter|#eval\b',f.decode()))
prefix="Chan.Defs.Signal."; roots="ConstructionOutcome Rhythm constructionOutcome? inConstruction instDecidableEqConstructionOutcome instDecidableEqRhythm rhythmAt?".split()
def canonical(raw):
    data=json.loads(raw)
    return raw==(json.dumps(data,indent=2,sort_keys=True,ensure_ascii=False)+'\n').encode()
lb,lh=(blob(c,lock) for c in [b,h]); a,z=map(json.loads,(lb,lh))
print("声明锁",len(a),len(z),"旧删",len(a.keys()-z.keys()),"旧改",sum(a[k]!=z[k] for k in a.keys()&z.keys()),"新增",len(z.keys()-a.keys()))
counts=Counter(next((q for q in roots if k==prefix+q or k.startswith(prefix+q+".")),"超界") for k in z.keys()-a.keys())
print("分组",[(q,counts[q]) for q in roots],"超界",counts["超界"])
print("基线、候选按键排序且规范编码",canonical(lb),canonical(lh))
allow=".github/devskim-reviewed-1488.json"
x,y=(json.loads(blob(c,allow)) for c in [b,h])
for d in [x,y]:
    ent=next(e for e in d['files'] if e['path']==lock)
    if d is y: print("锁原件与登记摘要",hashlib.sha256(lh).hexdigest(),bytes(ent['sha256_bytes']).hex(),"登记结果数",len(ent['results']))
    d['files'][d['files'].index(ent)]=lock
print("除此项其余清单有无变动",x!=y,"其他文件项数",len(x['files'])-1)
hy="formal_math/HISTORY.md"; yy="formal_math/formalization.yaml"
def histories(c):
    out={}
    for line in blob(c,hy).decode().splitlines():
        m=re.match(r'^- \*\*(B-\d+)\*\*（[^）]*）：(.*)$',line)
        if m: out[m[1]]=m[2]
    return out
ah,zh=map(histories,[b,h])
ys=[{row['id']:row for row in yaml.safe_load(blob(c,yy))} for c in [b,h]]
print("YAML 有差的条目",[k for k in ys[0].keys()|ys[1].keys() if ys[0].get(k)!=ys[1].get(k)])
rows=[d['B-27'] for d in ys]
print("B-27 有差的字段",[k for k in rows[0].keys()|rows[1].keys() if rows[0].get(k)!=rows[1].get(k)])
print("模块列表",*[d['target_modules'] for d in rows])
for idx,d in enumerate([ah,zh]):
    for k in ['B-26','B-27']:
        print(k,['基线','候选'][idx],"去反引号相等",d[k].replace(chr(96),'')==ys[idx][k]['history_revision'])
