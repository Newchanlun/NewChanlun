"""检验同一分型骨架、同侧极值顺序和完整边图能否用单调原始下标重现。"""
from pathlib import Path
import re, subprocess
def And(*args):
    return '(and '+' '.join(args)+')' if args else 'true'
def up(a,b): return f'(< {a} {b})'
def le(a,b): return f'(<= {a} {b})'
def eq(a,b): return f'(= {a} {b})'
def solve(label,xs):
    body=['(set-logic QF_LIA)','(set-option :timeout 10000)']
    def emit(p): body.append('(assert '+p+')')
    def var(n):body.append('(declare-const '+n+' Int)');emit(le(0,n));return n
    n=len(xs);vs=[v for v,l,h in xs];L=[var('l'+str(i)) for i in range(n)];H=[var('h'+str(i)) for i in range(n)];A=[var('a'+str(i)) for i in range(n)]
    m,r=var('m'),var('r');body.append('(declare-const dis Bool)')
    for i in range(n):
        emit(le(L[i],H[i]))
        if i:
            v,w=(i-1,i) if vs[i-1]<vs[i] else (i,i-1)
            emit(And(up(L[v],L[w]),up(H[v],H[w]),up(A[i-1],A[i])))
    piv=[i for i in range(1,n-1) if (vs[i]>vs[i-1])!=(vs[i+1]>vs[i])]
    top=lambda i:vs[i]>vs[i-1]
    for i in piv:
        for j in piv:
            if i>=j:continue
            if top(i)==top(j):
                vec=H if top(i) else L
                emit(eq(vec[i],vec[j]) if vs[i]==vs[j] else up(vec[i],vec[j]) if vs[i]<vs[j] else up(vec[j],vec[i]))
                continue
            if j-i<3:continue
            b,t=(i,j) if top(j) else (j,i)
            ok=(vs[b]<vs[t] and xs[i][2 if top(i) else 1]+4<=xs[j][2 if top(j) else 1]
                and all(vs[b]<=vs[k]<=vs[t] for k in range(i,j+1)))
            wing=And(*(up(L[b],L[k]) for k in (t-1,t,t+1)),*(up(H[k],H[t]) for k in (b-1,b,b+1)))
            pred=And(le(m,j-i),le(f'(+ {A[i]} 1 {r})',A[j]),up(L[b],L[t]),up(H[b],H[t]),
              '(=> dis '+wing+')',*(le(L[b],L[k]) for k in range(i,j+1)),*(le(H[k],H[t]) for k in range(i,j+1)))
            emit(pred if ok else '(not '+pred+')')
    body+=['(check-sat)']
    path=Path('build')/(label+'.smt2');path.write_text('\n'.join(body)+'\n')
    print(label,subprocess.check_output(['z3',str(path)],text=True).strip())
src=Path('verify_all4_cex.lean').read_text()
for key,last in [('forming',(20,0,0)),('ext',(20,100,0))]:
    block=src.split('def '+key+'Spec :')[1].split(':=')[1].split(']')[0]
    xs=[tuple(map(int,t)) for t in re.findall(r'\((\d+), (\d+), (\d+)\)',block)]+[last]
    solve('source_'+key,xs)
for m in [0,1]:
    line=[x for x in Path('shortest.log').read_text().splitlines() if x.startswith('短证 '+str(m)+' ')][-1]
    solve('reduced_'+str(m),[tuple(map(int,t.split(','))) for t in line.split(':')[1].split()])
