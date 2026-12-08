from pathlib import Path
import re,subprocess as s
from collections import Counter
M=Path('/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2637-r1');base='d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d'
files=[Path(p) for p in Path('../files').read_text().splitlines()]
scans=[]
names=[]
full=[]
for p in files:
 d=p.read_text()
 hdr=re.findall(r'^(?:public )?import ([.\w]+)$',d,re.M)
 ns=re.search(r'^namespace (\S+)',d,re.M)[1]
 decl=re.findall(r'^(?:(private) )?(theorem|def|abbrev|structure) (\w+)',d,re.M)
 full.extend([ns+'.'+n for priv,kind,n in decl if not priv]);names.append(ns)
 bad=re.findall(r'(?<!\w)(sorry|admit|native_decide|axiom|unsafe|extern|implemented_by|partial|set_option|#eval)(?!\w)',d)
 c=Counter((i+' '+k).strip() for i,k,_ in decl)
 print(p.name,len(d.splitlines()),c['theorem'],c['abbrev'],c['private theorem'],'禁用',bad,'导入',','.join(hdr))
 assert not bad and 'Mathlib' not in hdr and not any(i.startswith('ChanTest') for i in hdr)
 scans+=re.findall(r'\b\d{3}:\d+\b',d)
# 从基线列出 formal_math 中所有 Lean 源文件。只有新命名空间或全限定声明的前缀才可能与本批重名。
roots=[n.rsplit('.',1)[1] for n in names]
x=s.run(['git','grep','-n','-E','|'.join(roots),base,'--','formal_math/*.lean'],capture_output=True,text=True)
assert x.returncode in (0,1)
print('基线新命名空间末名命中',x.stdout,'公开声明',len(full),'限定名去重',len(set(full)),'文档课行号',scans)
a=(M/'axioms.log').read_text()
hits=re.findall(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",a)
tot=Counter(tuple(sorted(q.strip() for q in axi.split(',') if q.strip())) for _,_,axi in hits)
assert len(hits)==49 and all(set(q)<=set(['Classical.choice','Quot.sound','propext']) for q in tot)
print('公理分布',tot)

