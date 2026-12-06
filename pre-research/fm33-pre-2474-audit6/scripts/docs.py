from pathlib import Path as P
import re,collections
a=P('../fm33-pre-2474-step6/baseline/formal_math/Chan/Defs/Base/Segment.lean');b=P('build/formal_math/Chan/Defs/Base/Segment.lean')
def docs(f):
 t=f.read_text()
 return {m[2]:m[1] for m in re.finditer(r'(/--(?:(?!-/)[\s\S])*?-/)\n\s*(?:def |inductive |abbrev |structure )?([\w.]+\??)',t)}
x,y=docs(a),docs(b)
def quotes(d):
 return [(n,l) for n,ds in d.items() for l in ds.splitlines() if re.match(r'^\s*\[(?:二级旁证 )?\d+:\d+\]',l)]
qa,qb=quotes(x),quotes(y)
print('引文行含空白及注释末尾，顺序与所附声明相等',len(qa),len(qb),qa==qb)
for n,doc in y.items():
 if x.get(n)!=doc:print(n, '\n',re.sub(r'^\s*\[(?:二级旁证 )?\d+:\d+\].*','',doc,flags=re.M).strip(),'\n')
