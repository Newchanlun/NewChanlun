import re, subprocess as sp
from pathlib import Path
repo = Path(__file__).resolve().parent/'build/repo'
file = 'formal_math/Chan/Audit/Math/LiteralRefutations.lean'
def source(rev):
    s = sp.check_output(['git','-C',repo,'show',rev+':'+file]).decode()
    assert '"' not in s and '/-' not in re.sub(r'/\-.*?\-/', '', s, flags=re.S)
    s = re.sub(r'/\-.*?\-/', lambda m: '\n', s, flags=re.S)
    s = re.sub(r'--[^\n]*', '', s)
    cuts = list(re.finditer(r'^(def|theorem|end) (\S+)',s,re.M))
    return (s[:cuts[0].start()].strip(), {m[2]:s[m.start():n].rstrip() for m,n in zip(cuts,[x.start() for x in cuts[1:]]+[len(s)])})
p,old = source('9a751ee')
q,new = source('4729cbf')
assert p == q
assert list(old) == [n for n in new if n in old] and all(old[n]==new[n] for n in old)
added = new.keys()-old.keys()
assert added == {'b36ConfirmBarsLong','b36FollowUpLong','b36_longWitness_no_top_fractal','b38TraceSameLevelDistinct','b38_sameLevelDistinct_no_branch'}
print('原定义',sum(v.startswith('def ') for v in old.values()),'原否定定理',sum(n.startswith('refute_') for n in old),'逐声明逐字相同。新增：',*sorted(added))
s=(repo/file).read_text()
for t in ['sorry','native_decide','axiom']:
    print(t,len(re.findall(r'\b'+t+r'\b',s)))
