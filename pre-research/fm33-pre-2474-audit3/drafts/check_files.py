from pathlib import Path
import re,collections
a=Path.cwd(); src=a/'NEW4'; last=a.parent/'fm33-pre-2474-stability/NEW4'
def files(root): return {p.relative_to(root):p for p in root.rglob('*.lean') if '.lake' not in p.parts}
def diff(one,two):
 x,y=files(one),files(two)
 return [str(p) for p in x if p not in y or x[p].read_bytes()!=y[p].read_bytes()], [p for p in y if p not in x]
print('固定 Defs',len(files(src/'Chan/Defs')),diff(src/'Chan/Defs',a/'tmp/formal_math/Chan/Defs'))
print('既有源码与新增文件',len(files(last)),diff(src,last))
new=[src/n for n in diff(src,last)[0]]
for k in ['sorry','admit','native_decide','axiom','unsafe','implemented_by','extern']:
 hits=[(str(f),i) for f in files(src).values() for i,l in enumerate(f.read_text().splitlines(),1) if re.search(r'(?<![\w])'+k+r'(?![\w])',l)];print(k,hits)
ns=[]; priv=[]; authored=re.findall(r'^#print axioms (\S+)',(a/'drafts/CheckStep3Axioms.lean').read_text(),re.M)
for f in new:
 txt=f.read_text(); publ=re.findall(r'^theorem (\w+)',txt,re.M); ps=re.findall(r'^private theorem (\w+)',txt,re.M);ns.extend(publ); priv.extend(ps);print(f.name,len(publ),len(ps))
 if ps:
  pos=txt.rfind('\nend '); (a/'drafts'/('Private'+f.name)).write_text(txt[:pos]+'\n'+'\n'.join('#print axioms '+n for n in ps)+'\n'+txt[pos:])
print('公开/私有/作者清单/无重复齐全',len(ns),len(priv),len(authored),collections.Counter(ns)==collections.Counter(k.split('.')[-1] for k in authored))
