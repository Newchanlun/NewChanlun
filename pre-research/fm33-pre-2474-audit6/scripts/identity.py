from pathlib import Path
import re,difflib
s=Path('build/research/ChanExplore/SegLandPatchEquiv.lean').read_bytes()
p=Path('build/formal_math/Chan/Defs/Base/Segment.lean').read_bytes()
def ds(s):
 return {m[1].decode():m[0].rstrip() for m in re.finditer(rb'^def ([^ (:\n]+).*?(?=^(?:/--|/-!|def |theorem |namespace |end |inductive |structure |abbrev )|\Z)',s,re.M|re.S)}
a,b=ds(s),ds(p)
for k in list(a)[:9]:
 x=a[k];y=b[k]
 print(k,len(x),len(y),x==y)
 if x!=y: print('\n'.join(list(difflib.unified_diff(x.decode().splitlines(),y.decode().splitlines()))[:30]))
