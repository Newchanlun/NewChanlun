from build import root
import re
p=root/'build/swap-src/Chan/Defs/Level/Canonical.lean'
q=root/'Research/ChanExplore/TopZero.lean'
def body(p,n): return re.search(r'^def '+n+r' .*?: Bool :=\n(.*?)(?=\n\n)',p.read_text(),re.M|re.S)[1]
assert body(p,'IsLocalCanonical').encode()==body(q,'IsTopZeroCanonical').encode()
print('候选与替换后谓词从 match 起至末尾逐字节相同')
for p in sorted((root/'Research').rglob('*.lean')):
 print(p.name,'同名声明',re.findall(r'^(?:private |protected )?(?:def|abbrev|structure|theorem|inductive) (CanonicalUniqueSpec|IsLocalCanonical|LocalCanonicalDecomp|InterfaceLaws|carryNineRule|noCapRule|sameLevelRule)\b',p.read_text(),re.M))
