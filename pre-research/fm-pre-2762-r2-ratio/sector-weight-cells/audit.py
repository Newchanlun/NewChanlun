"""Compare the small decision rule and real ordered trace streams, not only their lengths."""
from fractions import Fraction as F
from pathlib import Path
import gzip, subprocess, sys
from cells import atoms, affine, load_tape, weights_file
from traces import events

A='0:4@-4:16,+16:52,-52:64,+64:144|4:8@-144:180,+180:216,-216:228,+228:240|U'
B=A.replace('-52:64,+64:144','-52:72,+72:144')
H='0:6@-4:16,+16:52,-52:72,+72:96,-96:108,+108:144|6:10@-144:180,+180:216,-216:228,+228:240|E+'
C=A.replace('-52:64,+64:144','-52:108,+108:144')[:-1]+'E+'

def go(d):
    d=Path(d); q=load_tape(d/'stocks.tsv')
    def delta(w,i,j):
        a,b=affine(q,i,j); return a*w+b
    def rule(w):
        if delta(w,68,69)<=0: return A
        if delta(w,100,92)>=0: return B
        if delta(w,72,56)<0: return H
        if delta(w,68,60)<=0: return C
        return A
    def log(w):
        w=F(w)
        with gzip.open(d/f'trace-{w.numerator}-{w.denominator}.tsv.gz','rt') as f: return list(events(f))
    results = [s.split('\t') for s in (d/'official.tsv').read_text().splitlines()]
    assert len(results)==469
    for sw,obs in results:
        w=F(sw); assert rule(w)==obs
        assert (obs==H)==(delta(w,100,92)<0 and delta(w,72,56)<0)
        assert (obs.endswith('|E+'))==(delta(w,100,92)<0 and delta(w,68,60)<=0)
    print('四比较简式、两比较等权身份判据及两比较分支判据：469 个正式观测全部一致。')
    # Independently obtain another actual stream inside the certificate of 5/12.
    n,dn=2,5
    p=subprocess.run(['./run.zsh','--run','Trace.lean',str(n),str(dn)],capture_output=True,text=True,check=True)
    assert p.stdout.strip()==f'2/5\t{H}'
    rows=list(events(p.stderr.splitlines())); mid=log('5/12')
    assert rows==mid
    diff=[delta(w,8,69) for w in (F(2,5),F(5,12))]
    assert diff[0]>0>diff[1]
    print(f'2/5 与 5/12：{len(mid)} 条 (运算, i, j, 真值) 顺序全等；B8−B69 为 {diff[0]} 与 {diff[1]}。')
    for a,b in [('1/2','5/12'),('26/75','9/25'),('9/25','5/12'),('7/12','3/5'),('3/5','5/8'),('3/4','19/25'),('19/25','39/50')]:
        x,y=log(a),log(b)
        i=next(i for i,(r,s) in enumerate(zip(x,y)) if r!=s)
        assert x[i][:3]==y[i][:3]
        op,j,k,bit=x[i]; sl,ic=affine(q,j,k)
        print(a,b,i+1,op,j,k,int(bit),int(y[i][3]),sl,ic,sep='\t')
    cs=list(atoms(q)); near=set()
    for t in map(F,['1/3','9/25','1/2','3/5','19/25']):
        i=next(i for i,z in enumerate(cs) if z[0]==z[1]==t)
        near.update(z[2] for z in cs[i-1:i+2])
    weights_file(d/'near.tsv',sorted(near))
    with (d/'boundaries.tsv').open('w') as f:
        subprocess.run(['./run.zsh','--run','Consumer.lean','details',str(d/'near.tsv')],stdout=f,check=True)
if __name__=='__main__': go(sys.argv[1])
