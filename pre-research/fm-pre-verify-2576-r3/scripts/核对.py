from pathlib import Path
import subprocess as sp, re
from collections import Counter
root=Path(__file__).resolve().parents[1]
def git(*args):
    return sp.check_output(['git','-C',str(root/'checkout'),*args])
b='92813154b5a82427a9604cb2ee24a1e4dbe33925'
o='e456bf6dbaeb4e95e6dfeaccd9ac5b151faf9bb2'
r='67f766b0ade570bd85369203908e75318a83a669'
h='027f207bdb0f78ee78cba0904287a7d8a34bcb46'
def paths(a,b):
    return set(git('diff','--name-only',a,b).decode().splitlines())
pr=paths(b,h)
assert len(pr)==12
def strip(raw):
    out=bytearray(); i=0
    while i<len(raw):
        if raw.startswith(b'/-',i):
            i+=2; depth=1
            while depth:
                assert i<len(raw)
                if raw.startswith(b'/-',i): depth+=1; i+=2
                elif raw.startswith(b'-/',i): depth-=1; i+=2
                else: i+=1
        elif raw.startswith(b'--',i):
            k=raw.find(b'\n',i); i=len(raw) if k<0 else k
        elif raw[i]==34:
            j=i+1
            while raw[j]!=34: j+=2 if raw[j]==92 else 1
            j+=1; out.extend(raw[i:j]); i=j
        else: out.append(raw[i]); i+=1
    return bytes(out)
n="3c5aaef0a1008aedd2d4b403cdf5f78387840d69"
assert pr==paths(b,n)
for p in sorted(pr):
    assert strip(git("show",h+":"+p))==strip(git("show",n+":"+p)),p
    print(p,"去注释后字节相等")
