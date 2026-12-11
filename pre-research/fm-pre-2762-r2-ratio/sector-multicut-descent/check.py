"""逐拍独立算篮子；读取 Lean 原生账。这里没有段／枢解释器。"""
import csv
from fractions import Fraction as F
from pathlib import Path
import sys

d=Path(sys.argv[1])
def read_tapes(n):
    with (d/(n+'.tsv')).open() as f:
        rows=list(csv.DictReader(f,delimiter='\t'))
    assert [int(r['tick']) for r in rows]==list(range(242))
    return {k:[F(r[k]) for r in rows] for k in rows[0] if k!='tick'}
def mix(a,b,x=F(1,2),y=F(1,2)):
    return [x*u+y*v for u,v in zip(a,b,strict=True)]
worlds={}
for n in ('outer','box','signature'):
    vs=read_tapes(n)
    worlds[n]={'甲':vs['A'],'乙':vs['B'],'父':mix(vs['A'],vs['B'])}
vs=read_tapes('tree')
for n,rate in [('等权树',F(1,2)),('三倍左',F(3,2))]:
    w=dict(zip('甲乙丙丁', [vs[i] for i in 'ABCD']))
    w['左']=mix(w['甲'],w['乙'],rate,rate)
    w['右']=mix(w['丙'],w['丁'])
    w['根']=mix(w['左'],w['右'])
    worlds[n]=w
with (d/'word.tsv').open() as f:
    word=[(side,op,int(i),int(j),answer=='true') for side,op,i,j,answer in csv.reader(f,delimiter='\t')]
assert len(word)==2789
def members(s):return [v.split(';核=')[0] for v in s.split('|')]
outcomes={w:{} for w in worlds}
with (d/'ledgers.tsv').open() as f:
    labels=f.readline().split('\t')
    assert len(labels)==15
    for row in csv.reader(f,delimiter='\t'):
        if row[0]=='命中':continue
        w,n,p,x,y,dx,dy,box,pens,k,trace,book,br,end,ebr=row
        v=worlds[w][n]
        assert all(z>0 for z in v) and all((v[i]<v[j] if op=='lt' else v[i]<=v[j])==ans for _,op,i,j,ans in word)
        assert (v[96],v[180],v[228],v[180]-v[96],v[228]-v[96])==tuple(map(F,[p,x,y,dx,dy]))
        assert len(trace.split('|'))==int(k) and int(pens)==56
        assert len(members(book))==len(members(end))==2 and br==ebr
        if box=='true':
            assert br==('上涨' if v[180]>v[96] and v[228]>v[96] else '向上扩展') and k=='10'
            assert members(book)==['[0,6)@4:(some 144);Z=[4, 52, 96]','[6,10)@144:(some 240);Z=[144, 216]']
        outcomes[w][n]=((trace,members(book),br,members(end),ebr),br)
for w,hits in [('outer',(False,False)),('box',(False,False)),('signature',(False,True))]:
    o=outcomes[w]
    assert len(o)==3
    assert tuple(o[j][0]==o['父'][0] for j in '甲乙')==(False,False)
    assert tuple(o[j][1]==o['父'][1] for j in '甲乙')==hits
    print(w,'甲：'+o['甲'][1],'乙：'+o['乙'][1],'父：'+o['父'][1],sep='\t')
for w,expect in [('等权树','丙'),('三倍左','')]:
    o=outcomes[w]; assert len(o)==7
    reached=''.join(n for n,s in zip('甲乙丙丁','左左右右') if o['根'][0]==o[s][0]==o[n][0])
    assert reached==expect
    print(w,'根：'+o['根'][1],'整程同签名：'+(reached or '无'),sep='\t')
raw=(d/'box.tsv').read_text().splitlines()
i,a,b=raw[53].split('\t')
assert i=='52' and F(a)==28
# At t=52 make A exactly equal its t=4 price (30), violating the strict common background.
raw[53]='\t'.join((i,'30',b))
(d/'rejected.tsv').write_text('\n'.join(raw)+'\n')
