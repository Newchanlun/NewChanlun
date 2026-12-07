import collections,re
from pathlib import Path
paths=[Path('checkout') / l.split()[2] for l in Path('logs/paths.txt').read_text().splitlines()]
expected=set()
for p in paths:
    ns=[]
    for l in p.read_text().splitlines():
        if l.startswith('namespace '): ns.append(l.split()[1])
        elif ns and l=='end '+ns[-1]: ns.pop()
        m=re.match(r'^theorem ([^ ]+)|^def (frame_[tf])\b',l)
        if m: expected.add('.'.join(ns+[m[1] or m[2]]))
    assert not re.search(r'\b(sorry|native_decide|axiom)\b',p.read_text())
r=Path('logs/axioms.log').read_text()
pat=r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
out={n:tuple(sorted(a.split())) for n,a in re.findall(pat,r.replace(',',''))}
assert set(out)==expected and len(out)==93,(len(out),expected-set(out))
for n,items in sorted(out.items()):
    assert set(items) <= {'Classical.choice','propext','Quot.sound'}
    print(n, '：', '，'.join(items) or '无')
for kind in (False,True):
    print('见证定义' if kind else '公开定理',collections.Counter(a for n,a in out.items() if (n.endswith(('frame_t','frame_f'))) == kind))
print('12 份源文件：sorry、native_decide、axiom 的词命中均为零。')
