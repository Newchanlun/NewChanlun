from gen import *
c=(D/'orig/Collide.lean').read_text()
s=c.split('namespace Chan.Defs.Signal.N',1)[1].split('end Chan.Defs.Signal.N',1)[0]
main=(W/'formal_math/Chan/Defs/Signal/Rhythm.lean').read_text()
a={n:(k,norm(b)) for pr,k,n,b in decls(s) if not pr}
b={n:(k,norm(v)) for pr,k,n,v in decls(main) if not pr}
assert a.keys()==b.keys()
for n in a:
 print(n,'归一化的定义相同' if a[n]==b[n] else '出现差异')
 if a[n]!=b[n]:
  print(a[n],b[n])

