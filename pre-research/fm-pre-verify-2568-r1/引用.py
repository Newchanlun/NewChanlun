import contextlib,io
with contextlib.redirect_stdout(io.StringIO()):
 from 对账 import *
def out(p,s): (W/p).write_text(s)
full=set(); tests=[];loc=[]
for f in new:
 s=f.read_text()
 top=re.search(r'^namespace (.+)$',s,re.M)[1]
 opens=re.findall(r'^open .+$',s,re.M)
 for m in re.finditer(r'/(?:-!|--)(.*?)-/',s,re.S):
  ns=[]
  for ev in re.finditer(r'^(namespace|end) (.+)$',s[:m.start()],re.M):
   if ev[1]=='namespace':ns.append(ev[2])
   else:ns.pop()
  ns='.'.join(ns) or top
  for q in re.findall(r'`([^`\n]+)`',m[1]):
   full.update(v for v in re.findall(r'\bChan(?:Test)?\.(?:[\w?]+\.)*[\w?]+',q) if v not in modules and v not in ['Chan.Proofs'])
   if not re.fullmatch(r'[A-Za-z_][\w?.]*',q) or q in modules or q.startswith(('Chan.','ChanTest.')) or q.endswith('.lean'):continue
   key=(ns,q)
   if key not in tests:
    tests.append(key);loc.append((ns,q,f.name,s.count('\n',0,m.start())+1,opens))
out('全限定引用.lean',imports+''.join('#check @'+q+'\n' for q in sorted(full)))
buf=imports.splitlines()
mapping={}
for ns,q,f,ln,opens in loc:
 buf.extend(['namespace '+ns,*opens,'#check @'+q, 'end '+ns])
 mapping[len(buf)-1]=[f,ln,q]
out('简称引用.lean','\n'.join(buf)+'\n')
out('简称行号.json',json.dumps(mapping,ensure_ascii=False))
print('全限定名',len(full),'简称或局部记号',len(tests))
