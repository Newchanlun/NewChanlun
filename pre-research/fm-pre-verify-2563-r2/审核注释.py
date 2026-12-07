from pathlib import Path
from collections import defaultdict
import re,subprocess
d=Path(__file__).resolve().parent
repo=d/'build/candidate'
def git(*a):return subprocess.check_output(['git','-C',repo,*a])
def split(s):
    out=[]; docs=[]; i=0
    while i<len(s):
        if s.startswith('/-',i):
            j=i;i+=2;lev=1
            while lev:
                if i>=len(s):raise ValueError('未闭合')
                if s.startswith('/-',i):lev+=1;i+=2
                elif s.startswith('-/',i):lev-=1;i+=2
                else:i+=1
            if s.startswith(('/--','/-!'),j):docs.append((s.count('\n',0,j)+1,s[j:i]))
        elif s.startswith('--',i):
            i=s.find('\n',i)
            if i<0:i=len(s)
        elif s[i]=='"':
            j=i;i+=1
            while s[i]!='"':i+=2 if s[i]=='\\' else 1
            i+=1;out.append(s[j:i])
        else:out.append(s[i]);i+=1
    return ''.join(out), docs
files=git('diff','--name-only','74f4d38f7e','HEAD').decode().splitlines()
old='299890b4ee'
assert len(files)==11 and set(git('diff','--name-only',old,'HEAD').decode().splitlines())<=set(files)
toks=defaultdict(list)
for f in files:
    a,_=split(git('show',f'{old}:{f}').decode()); b,docs=split((repo/f).read_bytes().decode());print(f, a==b);assert a==b
    for n,dd in docs:
        for m in re.finditer(r'`([^`]+)`',dd):
            for t in re.findall(r"(?<![\w.])(?:[a-zA-Z_][\w'?!]*\.)+[a-zA-Z_][\w'?!]*",m[1]):
                toks[t].append((Path(f).stem,n+dd.count('\n',0,m.start()),m[1]))
with (d/'build/词表').open('w') as fp:
    for t,items in sorted(toks.items()):print(t,len(items),*items[0],sep='\t',file=fp)
