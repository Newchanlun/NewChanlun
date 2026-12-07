from pathlib import Path
import re, subprocess, json
P=Path('checkout/formal_math/Chan/Audit/Math/MainlinePenRefutations.lean')
pat=r'(?ms)^((?:private )?(?:theorem|def)) (\w+)\b(.*?)(?=^(?:(?:private )?(?:theorem|def) |end )|\Z)'
def read(p):
    s=re.sub(r'(?s)/-.*?-/','',p.read_text())
    return [(k,n,t.strip()) for k,n,t in re.findall(pat,s)]
orig={}
for p in sorted(Path('.').glob('refute_b7_*.lean')):
    for k,n,t in read(p):
        if n in orig: assert n=='mkBars' and orig[n]==(k,t)
        orig[n]=k,t
head=read(P)
assert list(orig)==[n for k,n,t in head]
for k,n,t in head:
    ok=(k,t.replace('¬ Chan.Audit.Literal.b7_', '¬ b7_'))==orig[n]
    print(k,n,ok)
    assert ok
s=P.read_text()
assert not re.findall(r'\b(?:sorry|native_decide|axiom|set_option)\b',s)
lit=Path('checkout/formal_math/Chan/Audit/Literal/MainlinePen.lean').read_text()
for num,line,quote in re.findall(r'引文：\[(\d+):(\d+)\]「(.*?)」',lit):
    lines=next(Path('checkout/docs/chanlun/text/blog').glob(num+'-*.md')).read_text().splitlines()
    source=lines[int(line)-1]
    assert quote in source and not re.search(r'[（(](?:娇)?注[:：]',source[:source.index(quote)+len(quote)])
    print(num,line,quote,[(i+1,x) for i,x in enumerate(lines) if '↑正文' in x][:1])
repo=['git','-C','checkout']
base=json.loads(Path('PR.json').read_text())['base']
target='formal_math/Chan/Audit/Math/LiteralRefutations.lean'
prior=subprocess.check_output(repo+['show',base+':'+target])
assert prior.count('否定对象仍是'.encode())==2
old=prior.replace('否定对象仍是'.encode(),'针对字面命题'.encode()).replace('` 的前提与结论）。'.encode(),'`，本见证满足该字面命题的前提，但不满足其结论）。'.encode())
assert old==Path('checkout',target).read_bytes()
print('两处替换之外逐字节一致')
