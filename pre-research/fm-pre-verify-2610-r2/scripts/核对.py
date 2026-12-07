from pathlib import Path
import json,re,subprocess,collections
root=Path(__file__).resolve().parents[1]; r=root/'checkout'; prev=root.parent/'fm-pre-verify-2610-r1'
h='3a06aad51d54aea8056cec71028733f52b336a7a'; b='dc21f39b075fdc0d91ebd3a45318b6e5c2104220'
old='f91b3d5849d928479d208386f020ca1337db854e'; fix='5dc844ce97fac1e413835bb1f2358823f597f49b'
pr=(root/'PR正文.md').read_text()
def git(*args):return subprocess.check_output(['git','-C',r,*args],text=True)
def show(commit,file):return git('show',f'{commit}:{file}')
def code(s):
    # 文件无多行字符串；保留所有代码行的缩进与分行，跳过空行。嵌套块注释和行注释不计。
    assert '"""' not in s
    out=[]; depth=0
    for line in s.splitlines():
        i=0; lineout=''; string=False
        while i<len(line):
            x=line[i:i+2]
            if depth:
                if x=='-/':depth-=1;i+=2
                elif x=='/-':depth+=1;i+=2
                else:i+=1
            elif string:
                lineout+=line[i]
                if line[i]=='"':string=False
                elif line[i]=='\\' and i+1<len(line):i+=1;lineout+=line[i]
                i+=1
            elif x=='--':break
            elif x=='/-':depth+=1;lineout+=' ';i+=2
            else:
                string=line[i]=='"';lineout+=line[i];i+=1
        if lineout.strip():out.append(lineout.rstrip())
    assert depth==0
    return '\n'.join(out)
def decls(s,kind):return re.findall(r'^'+kind+r' (\S+)',s,re.M)
paths=git('diff','--name-only',b,h).splitlines()
assert paths==[x.split('\t')[1] for x in (prev/'logs/paths.txt').read_text().splitlines()]
dst={}; byclass=collections.Counter(); public=set(); private={}
for f in paths:
    src=show(h,f); dst[f]=src; oldcode=code(show(old,f)); current=code(src)
    if f.endswith('CandidatesMirror.lean'):
        im='import Chan.Proofs.SymmetryBasics\n'
        assert im not in oldcode and current.count(im)==1
        current=current.replace(im,'')
        for a,other in [('gapUp','gapDown'),('gapDown','gapUp')]:
            particular=f'{a} (dualBar a) (dualBar b) ↔ {other} a b :='
            after=particular+f'\n  Chan.Proofs.SymmetryBasics.dualBar_{a} a b'
            before=particular+' by\n  simp [gapUp, gapDown, dualBar, OrderDual.toDual_lt_toDual]'
            assert current.count(after)==oldcode.count(before)==1
            current=current.replace(after,before)
    assert oldcode==current,f
    names=decls(code(src),'theorem')
    count=len(names); lines=len(src.splitlines()); group='一般' if '/Proofs/' in f else '见证'
    byclass[group+'行']+=lines; byclass[group+'定理']+=count; byclass[group+'文件']+=1
    ns=re.search(r'^namespace (\S+)',src,re.M)[1]; assert f'| `{f}` | {lines} | {count} | `{ns}` |' in pr
    for n in names:public.add((f,ns+'.'+n))
    for i,line in enumerate(src.splitlines(),1):
        if m:=re.match(r'^private theorem (\S+)',line):private[m[1]]=(f,i)
    assert lines<=1000 and not re.search(r'\b(sorryAx|sorry|admit|native_decide|axiom)\b',src)
    print('代码逐行相同（扣除两个指定证明和一个普通导入）',f,lines,count)
print('统计',dict(byclass))
assert len(public)==78 and len(private)==23
materials={p.name:p for p in (prev/'materials').rglob('*.lean')}; assert len(materials)==9
rows=re.findall(r'^\| (研究|独审) \| `([^\x60]+)` \| `([^\x60]+)` \| `([^\x60]+)` \| `([^\x60]+)` \|$',pr,re.M)
expected=set(); private_src={}; srcs={}
for fn,p in materials.items():
    src=p.read_text(); srcs[fn]=src; n=re.search(r'^namespace (\S+)',src,re.M)
    group='研究' if 'fm-pre-2597-second' in str(p) else '独审'
    for k in decls(code(src),'theorem'):
        expected.add((group,fn,n[1]+'.'+k))
    for i,line in enumerate(src.splitlines(),1):
        if m:=re.match(r'^private theorem (\S+)',line):private_src[m[1]]=(fn,i)
    checks=re.findall(r'^(#check |#print axioms )(.+)',src,re.M)
    print(fn,'公开',len(decls(code(src),'theorem')),'私有',len(decls(code(src),'private theorem')),'类型检查',sum(a=='#check ' for a,_ in checks),'公理打印',sum(a=='#print axioms ' for a,_ in checks))
assert len(rows)==len(expected)==78 and {x[:3] for x in rows}==expected and {x[3:] for x in rows}==public
r1=json.loads((prev/'logs/陈述对照.json').read_text())
assert {(Path(x['材料']['file']).name,x['材料']['ns']+'.'+x['名称'],str(Path(x['入库']['file']).relative_to('checkout')),x['入库']['ns']+'.'+x['名称']) for x in r1}=={x[1:] for x in rows}
assert all(x[2].split('.')[-1]==x[4].split('.')[-1] for x in rows)
print('公开表：两端与逐行配对均相符，78 行。')
table=re.findall(r'^\| `([^\x60]+\.lean):(\d+):([^\x60]+)` \| `([^\x60]+\.lean):(\d+):([^\x60]+)`(.*?) \|$',pr,re.M)
assert len(table)==len(private_src)==25 and {x[2] for x in table}==set(private_src)
for fn,i,n,f,j,k,note in table:
    assert private_src[n]==(fn,int(i)); line=dst[f].splitlines()[int(j)-1]
    if note:
        field={'rsSteps_observed':'observed','rsSteps_chronological':'chronological'}[n]
        assert k=='mkSubConsolFrame.'+field and line.strip()==field+' := by' and n not in private
        assert re.findall(r'^def (\S+)', '\n'.join(dst[f].splitlines()[:int(j)]),re.M)[-1]=='mkSubConsolFrame'
    else:assert k==n and private[n]==(f,int(j))
    print('私有去向',fn,i,n,f,j,k)
ov=re.findall(r'^\| `([^\x60]+\.lean):(\d+)`（`([^\x60]+)`） \| `([^\x60]+\.lean):(\d+)`（`([^\x60]+)`） \| (.+?) \|$',pr,re.M)
oldov=set(); derived={'gapUp_dualBar','gapDown_dualBar','dualCenter_zZone_hull'}
for line in (prev/'logs/私有重叠.txt').read_text().splitlines():
    l,t=line.split();lf,li,ln=l.split(':');tf,ti,tn=t.split(':')
    if ln not in derived:oldov.add((lf,ln,tf,ti,tn))
assert len(ov)==len(oldov)==12 and {(Path(f).stem,n,Path(g).stem,j,k) for f,i,n,g,j,k,_ in ov}==oldov
for f,i,n,g,j,k,msg in ov:
    assert private[n]==(f,int(i)) and show(b,g).splitlines()[int(j)-1].startswith('private theorem '+k+' ')
    assert '本文件以私有声明重证' in msg
    print('私有同题',f,i,n,g,j,k)
prints=re.findall(r'^#print axioms (\S+)',srcs['AxiomsCheck.lean'],re.M)
assert len(prints)==56 and {x.split('.')[-1] for x in prints}=={x[2].split('.')[-1] for x in expected if x[0]=='研究'}
for fn,k,c in [('Audit2597.lean',6,10),('Compatibility2597.lean',0,3),('Gates2597.lean',0,3),('Matrix2597.lean',0,5),('Phase2597.lean',0,1)]:
    assert len(decls(srcs[fn],'#check'))==k and len(decls(srcs[fn],'#print axioms'))==c
mt=srcs['Matrix2597.lean'].splitlines(); assert mt[57].startswith('#print axioms ') and len(decls('\n'.join(mt[58:]),'theorem'))==2
assert len(re.findall(r'^import ',srcs['AxiomsCheck.lean'],re.M))==3
for log in ('gate-run5.log','gate-run6-r2.log'):
    s=(root.parent/'fm-pre-2604-land'/log).read_text()
    readings='\n'.join(x for x in s.splitlines() if x.startswith(('FM MODE ','FM RUNNER ','FM STEP ','FM RESULT ')))
    assert readings in pr; print('作者原日志与正文逐行相同',log)
for row in git('diff','--numstat',old,fix).splitlines():
    a,z,p=row.split('\t'); assert f'`{p}`：+{a}/-{z} 行' in pr
assert pr.splitlines()[-1]=='作者模型：gemini-4-neon。'
print('末行及返修逐文件统计相符。')
