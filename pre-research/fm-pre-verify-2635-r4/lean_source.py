from pathlib import Path
import re, sys, subprocess
from collections import Counter
from git_check import paths,VB,B,H

def strip_comments(s):
    i=depth=0
    out=[]
    while i<len(s):
        if s[i:i+2]=='/-':
            depth+=1; i+=2; out.append(' ')
        elif depth and s[i:i+2]=='-/':
            depth-=1; i+=2; out.append(' ')
        elif depth:
            if s[i]=='\n': out.append('\n')
            i+=1
        elif s[i:i+2]=='--':
            j=s.find('\n',i); i=len(s) if j<0 else j
        elif s[i]=='"':
            j=i+1
            while j<len(s):
                if s[j]=='\\': j+=2; continue
                if s[j]=='"': j+=1; break
                j+=1
            out.append('"_"'+'\n'*s[i:j].count('\n'))
            i=j
        else: out.append(s[i]); i+=1
    assert depth==0
    return ''.join(out)

def scan_shape():
    for tag,ps in [('PR',paths(B,H)),('AUDIT',paths(VB,B))]:
        heads=Counter()
        special=[]
        for p in ps:
            source=strip_comments(Path(p).read_text())
            header=source.splitlines()
            for line in header:
                if line and not line[0].isspace():
                    k=line.split()[0]
                    heads[k]+=1
                    if k in ('namespace','section','end','import','export','open','deriving','mutual') or k.startswith('@') or '_root_' in line:
                        special.append(line)
        print(tag,heads)
        print('\n'.join(sorted(set(special))))
if __name__=="__main__":
    scan_shape()
