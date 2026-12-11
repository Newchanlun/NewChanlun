"""Enumerate weak-order cells and consume the unmodified rational parser's results."""
from fractions import Fraction as F
from itertools import combinations, groupby
from pathlib import Path
import sys

def load_tape(path):
    rows = [s.split() for s in Path(path).read_text().splitlines()]
    assert [int(t) for t, _, _ in rows] == list(range(242))
    quotes = [(F(p), F(q)) for _, p, q in rows]
    assert all(p > 0 and q > 0 for p,q in quotes)
    return quotes

def affine(quotes,i,j):
    p,q = quotes[i]; r,s = quotes[j]
    return (p-q)-(r-s), q-s

def cross(a,b):
    return -b/a if a else None

def atoms(quotes):
    cuts = {F(0),F(1)}
    for i,j in combinations(range(len(quotes)),2):
        c = cross(*affine(quotes,i,j))
        if c is not None and 0<c<1: cuts.add(c)
    cuts = sorted(cuts)
    for a,b in zip(cuts,cuts[1:]):
        yield (a,b,(a+b)/2)
        if b<1: yield (b,b,b)

def span(group):
    a,b,_ = group[0]; c,d,_ = group[-1]
    return ('[' if a==b else '(') + str(a) + ',' + str(d) + (']' if c==d else ')')

def weights_file(path,ws):
    Path(path).write_text(''.join(f'{w.numerator}\t{w.denominator}\n' for w in ws))

def generate(directory):
    d=Path(directory)
    xs=list(atoms(load_tape(d/'stocks.tsv')))
    weights_file(d/'weights.tsv',[x[2] for x in xs])
    (d/'atoms.tsv').write_text('lo\thi\tw\n'+''.join(f'{a}\t{b}\t{w}\n' for a,b,w in xs))

def summarize(directory):
    d=Path(directory); xs=list(atoms(load_tape(d/'stocks.tsv')))
    ledger=[(F(w),v) for w,v in (s.split('\t') for s in (d/'official.tsv').read_text().splitlines())]
    assert [w for w,_ in ledger]==[w for _,_,w in xs]
    with (d/'outputs.tsv').open('w') as f:
        print('weights\tatoms\tordered selected segment windows/directions/source spans + branch',file=f)
        for v,g in groupby(zip(xs,ledger),key=lambda j:j[1][1]):
            rows=[x for x,_ in g]
            print(span(rows),len(rows),v,sep='\t',file=f)

if __name__=='__main__':
    {'generate':generate,'summarize':summarize}[sys.argv[1]](sys.argv[2])
