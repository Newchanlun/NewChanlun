from pathlib import Path
import re,subprocess
def git(*a,stdin=None):return subprocess.check_output(['git','-C','checkout',*a],input=stdin)
b='ffa1f20a528b31c8e71a733b2d13e6b1436b5ecb'
h='99d131772b3d81f861954268bcaf5eaebfb780bd'
r='fdd0948895bb9553ca115791d0e28dbb05bb3919'
oldb='7839cd90b09f9342f091d49d69c942c249323b8e'
assert git('merge-base',b,h).decode().strip()==b
assert git('rev-parse','HEAD').decode().strip()==h
for a,z in [(b,h),(oldb,'92bbdf8b5579e765a2d8ed9babf10deb2ab2ecba'),(oldb,'8a767cdcbd1f34c9c83773a715fabed129618679'),(b,r)]:
    patch=git('diff',a,z)
    print(a,z,git('patch-id','--stable',stdin=patch).decode().split()[0])
rels=git('diff','--name-only',b,h).decode().splitlines()
print(git('diff','--numstat',b,h).decode())
print('相对第一轮:',git('diff','--name-only',r,h).decode())
pr=Path('PR.md').read_text(); pr1=Path('../fm-pre-verify-2568-r1/PR.md').read_text()
def rows(s):return re.findall(r'^\| `fm-pre-.*$',s,re.M)
assert rows(pr)==rows(pr1) and len(rows(pr))==127
print('127 行去向表逐行相同')
fm=Path('checkout/formal_math')
files=[Path('checkout',f) for f in rels]
mods=['.'.join(f.relative_to(fm).with_suffix('').parts) for f in files]
# 沿用作者的反引号、全限定名和模块名排除口径。
exclude=set(mods)|{'Chan.Defs.Dynamics.DivGeometry','Chan.Proofs','ChanTest'}
pat=r"\b(?:Chan|ChanTest)(?:\.[A-Za-z0-9_?']+)+"
def refs(s):
    return {name for doc in re.findall(r'/\-[!\-](.*?)\-/',s,re.S) for tok in re.findall(r'`([^`\n]+)`',doc) for name in re.findall(pat,tok)}-exclude
allrefs=set().union(*(refs(f.read_text()) for f in files))
before=set().union(*(refs(git('show',r+':'+rel).decode()) for rel in rels))
assert len(before)==53
print('全限定名:', len(before),'到',len(allrefs),'新增',sorted(allrefs-before),'移除',sorted(before-allrefs))
Path('现头引用.lean').write_text(''.join('import '+m+'\n' for m in mods)+''.join('#check @'+n+'\n' for n in sorted(allrefs)))
suf='Chan.Proofs.DivergenceLimitsInternalBranch'
p=files[mods.index(suf)]
names=[suf+'.'+n for n in re.findall(r'^theorem (\w+)',p.read_text(),re.M)]
assert len(names)==13
Path('同模块公理.lean').write_text('import '+suf+'\n'+''.join('#print axioms '+n+'\n' for n in names))
for rel,f,m in zip(rels,files,mods):
    s=f.read_text()
    nums=[s.count('\n'),len(re.findall('^theorem ',s,re.M)),len(re.findall('^private theorem ',s,re.M))]
    assert (f'| `{rel}` | `{m}` | '+' | '.join(map(str,nums))+' |') in pr
    assert not re.search(r'\b(?:sorry|native_decide|axiom)\b',s)
assert not git('diff',b,h,'--','formal_math/statement-lock.json')
print('行数与逐文件声明计数吻合，声明锁差分为空。')
