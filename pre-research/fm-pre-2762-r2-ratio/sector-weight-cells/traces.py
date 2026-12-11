"""Solve the price guards actually emitted by the instrumented official parser.

Every piece is a contiguous group of open intervals and/or singleton atoms.
Equality outcomes and their complements are not strengthened to three-way signs.
"""
from fractions import Fraction as F
import gzip, subprocess, sys
from pathlib import Path
from collections import Counter
from operator import lt,le,eq
from cells import affine, atoms, cross, load_tape, span

OPS={'lt':lt, 'le':le, 'eq':eq}

def holds(row,quotes,w):
    op,i,j,bit=row
    a,b=affine(quotes,i,j)
    return OPS[op](a*w+b,0)==bit

def events(src):
    for line in src:
        start,op,si,sj,sbit=line.rstrip('\n').split('\t')
        assert start=='CMP' and op in OPS and sbit in ('0','1')
        i,j=int(si),int(sj); assert 0<=i<242 and 0<=j<242
        yield op,i,j,sbit=='1'

def small_atoms(bds):
    cuts=sorted({F(0), F(1), *bds})
    for a,b in zip(cuts,cuts[1:]):
        yield a,b,(a+b)/2
        if b<1: yield b,b,b

def solve(guards,quotes,at):
    dynamic={}
    for g in guards:
        assert holds(g,quotes,at), (at,g)
        a,b=affine(quotes,g[1],g[2])
        c=cross(a,b)
        if c is not None and 0<c<1: dynamic[g]=c
    allowed=[]; group=[]
    for z in small_atoms(dynamic.values()):
        if all(holds(g,quotes,z[2]) for g in dynamic): group.append(z)
        elif group: allowed.append(group); group=[]
    if group: allowed.append(group)
    return allowed, dynamic

def within(group,w):
    x,y=group[0],group[-1]
    return (w>x[0] or w==x[0]==x[1]) and (w<y[1] or w==y[0]==y[1])

def run(d):
    d=Path(d); d.mkdir(parents=True,exist_ok=True); tape=load_tape(d/'stocks.tsv')
    oracle=dict((F(w),v) for w,v in [s.split('\t') for s in (d/'official.tsv').read_text().splitlines()])
    total=[]; special=[F(1,2),F(1,3)]
    while True:
        # Choose one point of the uncovered complement. No all-pairs roots enter this search.
        bounds=[u for group,_,_ in total for u in (group[0][0],group[-1][1])]
        candidates=special+[r for _,_,r in small_atoms(bounds)]
        w=next((r for r in candidates if not any(within(g,r) for g,_,_ in total)),None)
        if w is None: break
        tag=f'{w.numerator}-{w.denominator}'
        cmd=['./run.zsh','--run','Trace.lean',str(w.numerator),str(w.denominator)]
        p=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
        if p.returncode: raise RuntimeError(p.stdout+p.stderr[:1200])
        outw,out=p.stdout.strip().split('\t'); assert F(outw)==w
        raw=p.stderr; counts=Counter(events(raw.splitlines()))
        with gzip.open(d/f'trace-{tag}.tsv.gz','wt') as f: f.write(raw)
        with (d/f'guards-{tag}.tsv').open('w') as f:
            print('op\ti\tj\tresult\tcalls\tslope\tintercept',file=f)
            for g,n in sorted(counts.items()):
                op,i,j,bit=g; a,b=affine(tape,i,j)
                print(op,i,j,int(bit),n,a,b,sep='\t',file=f)
        allowed,_=solve(counts,tape,w)
        for group in allowed: total.append((group,w,out))
        print(w,','.join(span(g) for g in allowed),sum(counts.values()),len(counts),out,sep='\t',flush=True)
        assert any(within(g,w) for g in allowed)
    # Validate the independent cover against every actual all-pairs-cell rational run.
    for _,_,r in atoms(tape):
        hits=[out for g,_,out in total if within(g,r)]
        assert hits==[oracle[r]], (r,hits,oracle[r])
    print(f'分区由实际比较独立生成；{len(oracle)} 个弱序单元全部与正式消费者一致。',file=sys.stderr)
if __name__=='__main__': run(sys.argv[1])
