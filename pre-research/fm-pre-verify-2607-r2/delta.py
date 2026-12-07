from pathlib import Path
import json,subprocess as sp,re,difflib
t=Path(__file__).resolve().parent
r=Path('/Volumes/AgentStorage/fm/work/verify-2607-r2')
git=lambda *a:sp.check_output(['git','-C',r,*a])
b1='703d9e2c18c6b604016e41f6fcc149f0f4abe38e'
h1='31444e8cde4f5d4ffff422545ee134df4a89469e'
fix='81e835f726e3c5c5eb571c25a2ce2e1727ae9173'
b2='dacdab9ead1f96e4abd55bf39a8cc9207fd17d37'
h2='755fbafe43e82031caa164f4163eb4f317a0e4e2'
old=(t/'first-review.md').read_text()
pairs=re.findall(r'原句：\s*```text\n([^\n]+)\n```\s*替换句：\s*```text\n([^\n]+)\n```',old)
assert len(pairs)==2
paths=git('diff','--name-only',h1,fix).decode().splitlines()
print('返修差分\n'+git('diff','--numstat',h1,fix).decode().strip())
assert paths==['formal_math/HISTORY.md','formal_math/formalization.yaml']
for p,(a,z) in zip(paths,pairs):
    prior=git('show',h1+':'+p)
    changed=git('show',fix+':'+p)
    head=git('show',h2+':'+p)
    assert prior.count(a.encode())==changed.count(z.encode())==head.count(z.encode())==1
    assert prior.replace(a.encode(),z.encode())==changed
    print(p,'原件照指定替换后全文件字节相等；合并后新句恰有一处')
mainpaths=git('diff','--name-only',b1,b2).decode().splitlines()
print('主干变动',*mainpaths,sep='\n')
pt='formal_math/Chan/Defs/Signal/Points.lean'
assert mainpaths==[pt,*paths]
for p in paths:
    patch=git('diff','-U0',b1,b2,'--',p).decode()
    (t/('main-'+Path(p).name+'.txt')).write_text(patch)
print(git('diff','--numstat',b1,b2).decode().strip())
trusted=['formal_math/statement-lock.json','formal_math/verification/','formal_math/lakefile.toml','formal_math/lake-manifest.json','formal_math/lean-toolchain','formal_math/ChanTest/Probe.lean','scripts/fm_env.sh',':(glob).github/workflows/formal-math*.yml']
print('声明锁与受信路径差分',git('diff','--name-only',b1,b2,'--',*trusted).decode().splitlines())
def point(c):return git('show',c+':'+pt)
# 仅去除已知这三个文档串，保留其余每个字节。
def redact(raw):
    dat=raw
    for fn in (b'secondStrength?',b'isSecondBuy',b'isSecondSell'):
        end=dat.index(b' -/\ndef '+fn)+len(b' -/')
        start=dat.rindex(b'/--',0,end)
        dat=dat[:start]+b'/-- -/'+dat[end:]
    return dat
print('Points 去掉三处文档串后字节相等',redact(point(b1))==redact(point(b2)))
print('两个提交的身份元数据\n'+git('log','--no-walk','--format=%H %an %s',h2,fix).decode().strip())
prev=json.loads((t.parent/'fm-pre-verify-2607-r1'/'pr.json').read_text())['body']
now=json.loads((t/'pr.json').read_text())['body']
delta=''.join(difflib.unified_diff(prev.splitlines(True),now.splitlines(True),fromfile='第一轮',tofile='本轮'))
(t/'body-diff.txt').write_text(delta)
