from inspect_local import fm,files,Path
import re,collections,math
def sigs(p):
    s=re.sub(r'/-[\s\S]*?-/|--[^\n]*','',p.read_text())
    for m in re.finditer(r'(?m)^(?:@\[[^\n]*?\]\s*)?(?:(?:public|protected)\s+)?(?:theorem|lemma)\s+([^\s(:{]+)',s):
        t=s[m.end():]
        end=re.search(r':=\s*(?:by\b|rfl\b)|:=\s*\n(?:  [^\s]|$)|\n(?=theorem|/-|end\b)',t)
        t=t[:end.start()] if end else t[:t.find(':=')]
        tokens=re.findall(r'\b[A-Za-z_]\w*[?!\']?',t)
        yield m[1],set(tokens)
targets={a for a,_ in files()}
base=[(str(p.relative_to(fm)),n,ts) for path in ['Chan','ChanTest','ChanDyn','ChanChallenge','ChanExplore'] for p in (fm/path).rglob('*.lean') if p not in targets for n,ts in sigs(p)]
df=collections.Counter(t for _,_,ts in base for t in ts)
weights={t:math.log((len(base)+1)/(freq+1)) for t,freq in df.items()}
print('基线公开源码候选',len(base))
for p in sorted(targets):
    for n,ts in sigs(p):
        rank=[]
        for bp,bn,bt in base:
            a,b=ts&bt,ts|bt
            best=sum(weights.get(t,6) for t in a)/max(1,sum(weights.get(t,6) for t in b))
            if best>=0.48:rank.append((round(best,3),bp,bn))
        if rank: print(p.stem,n,sorted(rank,reverse=True)[:4])
