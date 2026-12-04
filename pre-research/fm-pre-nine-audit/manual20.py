from pathlib import Path
import ast, re,itertools
A=Path(__file__).resolve().parent
def flatten(t): return sum((flatten(x) for x in t),[]) if isinstance(t,tuple) else [t]
def ranges(ps):return [(min(a,b),max(a,b)) for a,b in zip(ps,ps[1:])]
def hull(ss):return (min(l for l,h in ss),max(h for l,h in ss))
def inter(ss):return (max(l for l,h in ss),min(h for l,h in ss))
def nonempty(b):return b[0]<=b[1]
def seed(ss):return any(nonempty(inter(ss[t:t+3])) for t in range(len(ss)-2))
def box(b):return f'[{b[0]},{b[1]}]'
print('编号｜价位序列（不加分隔，每位一顶点）｜块 [i,j)｜首核起点/前枢末/离开/后枢起点｜前核:Z外缘 → 后核:Z外缘｜候选掩码')
print('掩码 8/4/2/1 = 左组含核/中组含核/右组含核/三凸包相交；15 才通过。候选按起点、总长、左长、中长升序。')
for no,line in enumerate((A/'inspect20.log').read_text().splitlines(),1):
 m=re.fullmatch(r'ps=(\[.*?\]) block=(\d+):(\d+) first=(\d+) wins=true cap=false bound=true path2=true proof=(\[.*?\]) candidates=(\[.*\])',line)
 ps=ast.literal_eval(m[1]);i,j,s=map(int,m.group(2,3,4));es=ast.literal_eval(m[5]); cs=ast.literal_eval(m[6]);assert len(es)>0
 e,k,t,l,h,L,H,l2,h2,L2,H2=flatten(es[0]);ss=ranges(ps)
 def z(a,b):return (inter(ss[a:a+3]),hull([ss[x] for x in range(a,b) if (ps[x]<ps[x+1])==(ps[a]<ps[a+1])]))
 u,v=z(s,e),z(t,j);assert u==((l,h),(L,H)) and v==((l2,h2),(L2,H2)) and not nonempty(inter([u[0],v[0]])) and nonempty(inter([u[1],v[1]]))
 allc=[]
 for left in range(i,j-8):
  for n in range(9,j-left+1,2):
   for a in range(3,n-5,2):
    for b in range(3,n-a-2,2):
     ar=[ss[left:left+a],ss[left+a:left+a+b],ss[left+a+b:left+n]]
     mask=8*seed(ar[0])+4*seed(ar[1])+2*seed(ar[2])+int(nonempty(inter(list(map(hull,ar)))))
     allc.append([left,n,a,b,mask])
 assert allc==[flatten(x) for x in cs] and all(t[-1]!=15 for t in allc)
 print(f'{no:02}｜{"".join(map(str,ps))}｜[{i},{j})｜{s}/{e}/{k}/{t}｜{box(u[0])}:{box(u[1])} → {box(v[0])}:{box(v[1])}｜'+(','.join(str(t[-1]) for t in allc) or '无：不足9段'))
