import os, re, subprocess, collections
from pathlib import Path
root=Path.cwd(); fm=root/'checkout/formal_math'
pfiles=sorted(fm.glob('**/PenInvariants*.lean'))
env=dict(os.environ,LEAN_PATH=':'.join(map(str,[root/'local-build',*Path('/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages').glob('*/.lake/build/lib/lean')])))
# 检查作为声明、构造器或投影使用的简称。数学记号、局部变量及字段表达式另行辨认。
names=set('EdgeRel MemberInv ClusterInv StackInv StackBestInv StackPolInv TripleKind FractalKind MergedBar LocalFractal RetainedFractal Pen PenOnlineState PenPivotCluster ValidPenDecomp ValidPenDecompOld ValidPenPair OrderDual OrderDual.toDual dualBar dualLocalFractal dualMergedBar dualOnlineState dualPen flipTriple preferPivot stepPivots rewindPivots penRepair penChoicesSaturated penChoicesSaturatedOld penChainUndominated penOnlineState parsePens penPivots scanFractalsFrom requireDisjointFractal first lowAt highAt prefixRev some none false true foldl'.split())
lines=['import '+'.'.join(p.relative_to(fm).with_suffix('').parts) for p in pfiles]
record={}
for p in pfiles:
 s=p.read_text(); mod=re.search(r'^namespace (\S+)',s,re.M)[1]
 lines+=['namespace '+mod]+re.findall(r'^open [^\n]*',s,re.M)
 locals=set(re.findall(r'^(?:private )?(?:theorem|structure|abbrev|def) (\w+)',s,re.M))
 found=collections.defaultdict(list)
 for m in re.finditer(r'/(?:--|-!)[\s\S]*?\-/',s):
  for t in re.finditer(r'`([^`]+)`',m[0]):
   for n in re.findall(r'(?<![.\w])(?:[A-Za-z_]\w*\.)*[A-Za-z_]\w*(?![\w.])',t[1]):
    if n in (names|locals):found[n].append(s.count('\n',0,m.start()+t.start())+1)
 for n,ls in sorted(found.items()):
  if re.search(r'^private (?:structure|def|theorem) '+n+r'\b',s,re.M): continue
  lines.append('#check @'+n); record[len(lines)]=[p.stem,n,sorted(set(ls))]
 lines+=['end '+mod]
path=root/'简称.lean';path.write_text('\n'.join(lines)+'\n')
p=subprocess.run([Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean',str(path)],env=env,text=True,stdout=subprocess.PIPE)
(root/'简称.log').write_text(p.stdout)
for i in re.findall(r'简称.lean:(\d+):\d+: error',p.stdout): print(*record[int(i)])
