from concurrent.futures import ThreadPoolExecutor, as_completed
from itertools import product
from pathlib import Path
import os, subprocess, sys
root=Path(__file__).resolve().parent
v,stop,workers=map(int,sys.argv[1:4])
script=sys.argv[4] if len(sys.argv)>4 else 'RunDirect.lean'
jobs=[(a,b,c) for a,b,c in product(range(v+1),repeat=3) if a<b>c or a>b<c]
def tail(c,up,k):
    if k==0:return 1
    return sum(tail(i,not up,k-1) for i in range(v+1) if (i>c if up else i<c))
jobs.sort(key=lambda z:tail(z[2],z[1]>z[2],stop-2),reverse=True)
def work(t):
    a,b,d=t
    env=dict(os.environ,V=str(v),STOP=str(stop),A=str(a),B=str(b),D=str(d))
    p=subprocess.run(['lean','-j1',script],cwd=root/'NEW4',env=env,text=True,capture_output=True)
    if p.returncode: raise RuntimeError((t,p.stdout,p.stderr))
    return p.stdout
with ThreadPoolExecutor(workers) as pool:
    for f in as_completed([pool.submit(work,t) for t in jobs]):
        print(f.result(),end='',flush=True)
print('COMPLETE',len(jobs),flush=True)
