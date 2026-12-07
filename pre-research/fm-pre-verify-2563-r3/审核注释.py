from pathlib import Path
from collections import defaultdict
import re,subprocess
d=Path(__file__).resolve().parent
repo=d/'checkout'
def git(*a):return subprocess.check_output(['git','-C',repo,*a])
def split(s):
    out=[]; docs=[]; i=0
    while i<len(s):
        begin=i
        if s.startswith('/-',i):
            level=1;i+=2
            while level:
                assert i<len(s)
                if s.startswith('/-',i):level+=1;i+=2
                elif s.startswith('-/',i):level-=1;i+=2
                else:i+=1
            if s.startswith(('/-!','/--'),begin):docs.append(s[begin:i])
        elif s.startswith('--',i):
            i=s.find('\n',i)
            if i<0:i=len(s)
        elif s[i]=='"':
            i+=1
            while s[i]!='"':
                i+=2 if s[i]=='\\' else 1
            i+=1;out.append(s[begin:i])
        else:
            out.append(s[i]);i+=1
    return ''.join(out),docs
files=git('diff','--name-only','d1e9d5a','HEAD').decode().splitlines()
assert len(files)==11
toks=defaultdict(list)
for f in files:
    original=git('show','299890b4ee:'+f).decode()
    new=(repo/f).read_bytes().decode()
    assert split(original)[0]==split(new)[0],f
    assert git('rev-parse','3efbca1:'+f)==git('rev-parse','HEAD:'+f)
    print('通过',f)
    for doc in split(new)[1]:
        for span in re.findall(r'`([^`]+)`',doc):
            for t in re.findall(r"(?<![\w.])(?:[a-zA-Z_][\w'?!]*\.)+[a-zA-Z_][\w'?!]*",span):toks[t].append(f)
