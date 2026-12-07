from pathlib import Path
import re,collections
fm=Path('checkout/formal_math'); ps=sorted(fm.glob('**/PenInvariants*.lean'))
src=Path('sources/pen');pr=Path('PR.md').read_text()
decls=lambda s: [m.groups() for m in re.finditer(r'^(private )?(theorem|def|abbrev|structure) ([\w?\']+)',s,re.M)]
new={'.'.join(p.relative_to(fm).with_suffix('').parts)+'.'+n:k for p in ps for a,k,n in decls(p.read_text()) if not a}
lines=pr.splitlines()[51:83]
names=[re.search(r'\| `(Fm2560(?:Witness)?\.\w+)`',l)[1] for l in lines]
assert len(names)==len(set(names))==32
assert set(names)==set(re.findall(r'\| `(Fm2560(?:Witness)?\.\w+)`', (src/'REPORT.md').read_text()))
for l in lines:
 f,n=re.search(r'^\| `([^\x60]+)` \| `[^.]+\.(\w+)`',l).groups()
 assert (None,'theorem',n) in decls((src/f).read_text())
 if '不重复入库' not in l:
  dst=re.findall(r'`(Chan(?:Test)?\.[\w.]+)`',l)[-1];assert new[dst]=='theorem' and dst.endswith('.'+n)
print('原表32个唯一来源，29个同名定理，3个基线包装；表2.2另1项由基线取代。')
for p in sorted(src.glob('*.lean')):
 ds={n for a,k,n in decls(p.read_text()) if not a}
 same={n for n in ds if any(x.endswith('.'+n) for x in new)}
 print(p.name,len(ds),len(same),len(ds-same),'\n ',','.join(sorted(ds-same)))
for p in ps:
 text=p.read_text()
 print(p.stem,[(k,sum(1 for a,kk,n in decls(text) if not a and k==kk)) for k in ['theorem','def','abbrev','structure']])
 assert not re.search(r'\b(?:sorry|admit|native_decide|axiom|unsafe|set_option)\b',re.sub(r'/\-[\s\S]*?\-/|--[^\n]*','',text))
