from pathlib import Path
import re,subprocess,collections
p=Path('NEW4')
repo='/Users/silencehan/Projects/NewChanlun'
ref='d30836a667445adfa75ea4193db4a38af032f03f'
def git(*args): return subprocess.check_output(['git','-C',repo,*args])
fs=sorted(f for f in p.rglob('*.lean') if '.lake' not in f.parts)
hits=[(str(f),i,m[0]) for f in fs for i,line in enumerate(f.read_text().splitlines(),1) for m in re.finditer(r'\b(?:sorry|native_decide|axiom|unsafe|implemented_by|extern)\b',line)]
print('源码数',len(fs),'禁词命中',hits)
assert not hits
d=p/'Chan/Defs'
names=sorted(str(f.relative_to(d)) for f in d.rglob('*') if f.is_file())
base='formal_math/Chan/Defs/'
nn=git('ls-tree','-r','--name-only',ref,base).decode().splitlines()
assert [base+f for f in names]==nn
for name in names: assert (d/name).read_bytes()==git('show',ref+':'+base+name)
print('固定提交树与字节均相同：',ref,len(names))
for f in ['ChanExplore/Combo.lean','ChanExplore/Candidates2474.lean','ChanExplore/OldDoctrine.lean']:
 assert (p/f).read_bytes()==(Path('../fm33-pre-2474-table/NEW4')/f).read_bytes()
 print('与第一步逐字节相同',f)
logs=Path('logs/axioms.log').read_text().replace(',\n ', ', ').splitlines()
ax={}
for line in logs:
 m=re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]",line) or re.fullmatch(r"'([^']+)' does not depend on any axioms",line)
 if not m:
  print('未匹配行:',line);continue
 assert m[1] not in ax
 ax[m[1]]=m[2] if len(m.groups())==2 else ''
src={}
for f in ('ChanExplore/ComboStable','ChanExplore/ComboWellFormed','ChanExplore/ComboVariants','ChanExplore/ComboVariantsAgree','ChanTest/ComboExtremaWitness','ChanTest/ComboVariantsWitness','ChanTest/ComboVariantsTable26'):
 s=(p/(f+'.lean')).read_text()
 ns=re.search(r'^namespace (\S+)',s,re.M)[1]
 names=re.findall(r'^theorem (\w+)',s,re.M)
 src.update({ns+'.'+n:f for n in names})
 print(f,len(names))
print('按名核对',len(src),len(ax),src.keys()-ax.keys(),ax.keys()-src.keys())
assert src.keys()==ax.keys()
print('公理组合',collections.Counter(ax.values()))
for v in ax.values(): assert set(filter(None, v.split(', '))) <= {'propext','Quot.sound','Classical.choice'}
# independently match literals and theorem names in each of the three tables against candidate 7
baseline={}
for f in p.glob('ChanTest/Table2474*.lean'):
 for n,row in re.findall(r'^theorem cell_(\w+)_c7\s*:\s*runC7\s+(\w+\s+0\s*=\s*\[.*?\])\s*:= by decide \+kernel',f.read_text(),re.M): baseline[n]=row
cells=re.findall(r'^theorem d(\d)_(\w+)\s*:\s*runD(\d)\s+(\w+\s+0\s*=\s*\[.*?\])\s*:= by decide \+kernel',(p/'ChanTest/ComboVariantsTable26.lean').read_text(),re.M)
def norm(s):return ''.join(s.split())
assert len(baseline)==26 and len(cells)==78
assert {(int(a),n) for a,n,b,v in cells}=={(j,n) for j in [1,2,3] for n in baseline}
for a,n,b,v in cells: assert a==b and norm(v)==norm(baseline[n]),(a,n,v)
print('26 个指定有理数输入，起点 0，三个算子，78 条完整摘要等式与候选 7 同格相同。')
