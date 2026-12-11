"""Read the Lean prefix ledger. No look-ahead when deciding a branch."""
import json
from pathlib import Path

root = Path(__file__).resolve().parent
shards = [(1196,1511),(1512,1827),(1828,2144),(2145,2461)]

def rows(strict=True, stop=2461):
    for lo,hi in shards:
        last = None
        count = 0
        for line in (root/'logs'/f'{lo}.raw').read_text().splitlines():
            t = line.split('|')
            if not strict and len(t) not in (3,11): continue
            try:
                n,q = map(int,t[:2])
                if t[2]!='=':
                    last = list(map(json.loads,t[2:]))
            except (ValueError,IndexError):
                if strict: raise
                continue
            assert n == lo+count and len(last)==9
            count += 1
            yield n,q,last
            if n == stop:return
        if strict: assert count==hi-lo+1,(lo,hi,count)

def dirs(s,method):
    return ((s[1]>s[0])-(s[1]<s[0])) if method=='net' else s[6]

def matches(u,start,method):
    legs=u[start:start+3]
    return all(a[1]==b[0] and a[5]==b[4] for a,b in zip(legs,legs[1:])) and all(dirs(s,method)==d for s,d in zip(legs,(1,-1,1)))
