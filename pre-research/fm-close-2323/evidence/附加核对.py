from quotes import *
from build_probe import build,run
import re
# 从台账两处正文里挑出在已引用文件中声明的标识符，包括语句锁不收的证明。
prose='\n'.join(str(x[k]) for x in a for k in ('exact_proposition','history_revision'))
lex=set(re.findall(r"[A-Za-z][\w']*\??",prose,re.ASCII))
prods=set((out/'导入.txt').read_text().splitlines());prods.update('Chan.Proofs.'+v for v in ['CleanSplitBase','CleanSplitLaws','CleanSplitRelations','CleanSplitUpper','CanonicalTowerBase','CanonicalTowerExistence','CanonicalTowerHistory','RealEndpoints','PenBridge','ScanLoopTight','SegLandMain','SegLandPipeline','DynamicsCrossing','SameLevelSearchLead'])
published={}
for module in sorted(prods):
 p=fm/(module.replace('.','/')+'.lean');txt=p.read_text(); ns=re.findall(r'^namespace ([\w.]+)',txt,re.M)
 if not ns:continue
 for m in re.finditer(r'^(?:(?:public|noncomputable|protected) )*(theorem|lemma|def|structure|inductive|abbrev) ([A-Za-z][\w.?\']*)',txt,re.M):
  if m[2] not in lex or len(m[2])<4:continue
  # 模块内实际命名空间以声明前的 namespace/end 取值
  stack=[]
  for li in txt[:m.start()].splitlines():
   z=re.match(r'^namespace ([\w.]+)',li)
   if z:stack.append(z[1])
   e=re.match(r'^end ([\w.]+)\s*$',li)
   if e and stack and e[1]==stack[-1]:stack.pop()
  key='.'.join(stack+[m[2]]);published[key]=module
for n in sorted(set(published.values())):build(n)
path=out/'附加实名.lean';path.write_text('\n'.join('import '+x for x in sorted(set(published.values())))+'\n'+'\n'.join('#check '+x for x in sorted(published))+'\n')
print('检查声明',len(published),flush=True);sys.exit(run(['lean',str(path)]).returncode)
