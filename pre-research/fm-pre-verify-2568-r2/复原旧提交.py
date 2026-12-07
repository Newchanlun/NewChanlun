from pathlib import Path
import hashlib,re,subprocess
def git(*a,data=None):
    return subprocess.check_output(['git','-C','checkout',*a],input=data)
new='8a767cdcbd1f34c9c83773a715fabed129618679'
old='92bbdf8b5579e765a2d8ed9babf10deb2ab2ecba'
src=git('cat-file','commit',new)
m=re.search(rb'^committer (.* )([0-9]+) ([-+]\d{4})$',src,re.M)
t=int(m[2])
for sec in range(t-3600,t+1):
    buf=src[:m.start(2)]+str(sec).encode()+src[m.end(2):]
    if hashlib.sha1(b'commit '+str(len(buf)).encode()+b'\0'+buf).hexdigest()!=old:continue
    assert git('hash-object','-w','-t','commit','--stdin',data=buf).decode().strip()==old
    for c in [old,new]:
        print(git('show','-s','--format=%H%n%T%n%P%n%at %ct',c).decode())
    break
else: print('仅替换提交秒数未复原')
