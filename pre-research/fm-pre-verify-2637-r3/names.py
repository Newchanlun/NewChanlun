from commands import *
groups={}
for g in ['pr','up']:
    mods=set();decl=set();ns=set();imports=[];rows=[]
    for p in paths(g):
        mod='.'.join(p.relative_to('formal_math').with_suffix('').parts)
        mods.add(mod)
        stack=[]
        for n,line in enumerate(clean(p.read_text()).splitlines(),1):
            t=line.strip()
            m=re.fullmatch(r'namespace (\S+)',t)
            if m:
                stack.append(m[1]);q='.'.join(stack);ns.add(q);rows.append((p,n,'namespace',q));continue
            if t.startswith('end '):
                assert stack.pop()==t[4:];continue
            if m:=re.fullmatch(r'(?:public )?import ([A-Za-z0-9_.]+)',t):
                imports.append(m[1]);rows.append((p,n,'import',m[1]));continue
            if m:=re.match(r'(def|abbrev|theorem|structure|inductive)\s+([^\s(:{]+)',t):
                name=m[2]
                assert stack and not name.startswith('_root_.')
                q='.'.join(stack+[name])
                decl.add(q);rows.append((p,n,m[1],q))
        assert not stack
    (out/(g+'-names.log')).write_text('\n'.join('\t'.join(map(str,row)) for row in rows)+'\n')
    print(g,'modules',len(mods),'namespaces',len(ns),'explicit names',len(decl),'import lines',len(imports))
    groups[g]=mods,decl,ns,set(imports)
a,b=groups.values()
for label,x,y in [('declarations',a[1],b[1]),('namespaces',a[2],b[2]),('pr imports up',a[3],b[0]),('up imports pr',b[3],a[0])]:print(label,sorted(x&y))
